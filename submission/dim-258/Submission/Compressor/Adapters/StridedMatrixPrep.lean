import Submission.Compressor.Adapters.StridedCompRoundCore
import Submission.Compressor.Adapters.JalrWrap
import Submission.Compressor.Dual.MatrixPrep

/-!
# Zero-Copy Strided Matrix Preparation Kernels (`Compressor.Adapters.StridedMatrixPrep`)

100% relocatable over abstract `(regions : MemoryRegions)`, `(image : Image)`, `(base : Nat)`
via `SliceAt`, with **zero copy RAM** on host `n × n` Cholesky `MU` and full
`IsFullCalleeSaved` (`sp + all 13 IsCalleeSaved`) preservation:

1. `dualReverseWStridedCode` (31 instrs, leaf, 0 scratch): builds Mode B's strictly upper
   reversed factor `W_fp[i, j] = MU[(a + k - 1) - j, (a + k - 1) - i]` directly from strided
   `mu_sub_ptr` (`row_stride = n`) with tight span `stridedSpan k row_stride * L`.
2. `dualPrepULoStridedCode` (66 instrs = 45 main + 21 `biRoundShiftWordsCode`, 7-word save area):
   rounds strided strictly upper `U_hi[i, j]` (`row_stride_hi = n`, tight span
   `stridedSpan k row_stride_hi * L_hi`) directly into dense `k × k` `U_lo` for
   `compRoundTriStridedCode`.
-/

namespace Compressor.Adapters

open HermiteSVP.Riscv HermiteSVP.RiscvCandidate RiscvZkvm.Rv64 RiscvZkvm.Interpreter
open Compressor.Common Compressor.Primal Compressor.Dual

private theorem smp_pcAt_br (base : Nat) {a fromIdx toIdx : Nat} (ha : a = base + fromIdx)
    (hlo : -(4096 : Int) ≤ 4 * ((toIdx : Int) - (fromIdx : Int)))
    (hhi : 4 * ((toIdx : Int) - (fromIdx : Int)) < 4096) :
    pcAt a + signExtend13 (relBranchOff fromIdx toIdx) = pcAt (base + toIdx) := by
  rw [ha]; exact pcAt_add_signExtend13_rel hlo hhi

private theorem smp_pcAt_jl (base : Nat) {a fromIdx toIdx : Nat} (ha : a = base + fromIdx)
    (hlo : -(1048576 : Int) ≤ 4 * ((toIdx : Int) - (fromIdx : Int)))
    (hhi : 4 * ((toIdx : Int) - (fromIdx : Int)) < 1048576) :
    pcAt a + signExtend21 (relJalOff fromIdx toIdx) = pcAt (base + toIdx) := by
  rw [ha]; exact pcAt_add_signExtend21_rel hlo hhi

private theorem smp_mul_bv (a b : Nat) :
    BitVec.ofNat 64 a * BitVec.ofNat 64 b = BitVec.ofNat 64 (a * b) := by
  rw [← BitVec.ofNat_mul]

private theorem smp_sub_bv {a b : Nat} (hba : b ≤ a) (ha : a < 2 ^ 64) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, bv64_toNat_eq ha, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]
  omega

private theorem smp_addi_neg1_bv {a : Nat} (ha1 : 1 ≤ a) (ha : a < 2 ^ 64) :
    BitVec.ofNat 64 a + signExtend12 (BitVec.ofInt 12 (-1)) = BitVec.ofNat 64 (a - 1) := by
  have hneg : signExtend12 (BitVec.ofInt 12 (-1)) = BitVec.ofNat 64 (2 ^ 64 - 1) := by decide
  rw [hneg]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, bv64_toNat_eq ha, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]
  omega

private theorem fullCS_ne_leaf {r : Reg} (hr : IsFullCalleeSaved r) :
    r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x7 ∧ r ≠ .x16 ∧ r ≠ .x17 ∧
    r ≠ .x28 ∧ r ≠ .x29 ∧ r ≠ .x30 ∧ r ≠ .x31 := by
  rcases hr with rfl | hcs
  · decide
  · rcases hcs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      decide

private theorem smp_inline_copy_spec {regions : MemoryRegions} {image : Image}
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
        (smp_pcAt_jl (base + off) (by omega) (by decide) (by decide))
    have hm_pre : t5.mem = st.mem := hmt5.trans (hmt4.trans (hmt3.trans (hmt2.trans hmt1)))
    have hmem_only : MemOnlyIn st t8 dst (dst + 8 * L) := fun a ha hnot => by
      have ha_ne : a ≠ dst + 8 * m := by rcases hnot with h | h <;> omega
      unfold rdW MachineState.getMem at *
      rw [hmt8, hmt7]
      exact (hsd_other a ha ha_ne).trans (by rw [hm_pre])
    have hw_val : t5.getReg .x30 = rdW s (src + 8 * m) := by
      rw [hrt5 .x30 (by decide), hx30_4]
      exact (by unfold rdW MachineState.getMem; rw [hmt3, hmt2, hmt1] : rdW t3 _ = rdW st _).trans (hsrc_m m hm)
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
      (smp_pcAt_br (base + off) (by omega) (by decide) (by decide))
  have hrun := ((GuardedRunsLe.of_exact r1).thenDo rloop).thenDo (GuardedRunsLe.of_exact r3)
  refine ⟨s3, hrun.mono (by omega) (by omega), hp3,
    fun r h5 h6 h7 h30 => (hr3 r).trans (hreg2 r ⟨h5, h6, h7, h30⟩),
    ((MemOnlyIn.of_mem_eq hm1 _ _).trans hmloop).trans (MemOnlyIn.of_mem_eq hm3 _ _),
    fun m hm => (by unfold rdW MachineState.getMem; rw [hm3] : rdW s3 _ = rdW s2 _).trans (hdst2 m hm)⟩

-- =====================================================================
-- Section 1: Zero-Copy Strided `dualReverseWStridedCode` (31 instrs, leaf)
-- =====================================================================

/-- Relocatable leaf RV64IM kernel (31 instrs, 0 scratch) building Mode B's reversed
strictly upper factor `dst[i, j] := mu_sub[(k - 1 - j) * row_stride + (k - 1 - i)]`
(`0 ≤ i < j < k`) directly from a host `n × n` strided window `mu_sub_ptr` with **0 copy RAM**.
Args: `x10 = dst`, `x11 = mu_sub_ptr`, `x12 = row_stride`, `x13 = k`, `x14 = L`.
Preserves ALL `IsFullCalleeSaved` (`sp + ra, s0..s11`) and returns via `JALR x0, ra, 0`. -/
def dualReverseWStridedCode : List Instruction :=
  [ .base (.ADDI .x31 .x13 (BitVec.ofInt 12 (-1))) -- 0:  k - 1
  , .base (.ADDI .x16 .x0  (0 : BitVec 12))        -- 1:  i = 0
  , .base (.BGEU .x16 .x13 (relBranchOff 2 30))    -- 2:  if i >= k goto 30 (ret)
  , .base (.ADDI .x17 .x16 (1 : BitVec 12))        -- 3:  j = i + 1
  , .base (.BGEU .x17 .x13 (relBranchOff 4 28))    -- 4:  if j >= k goto 28 (next i)
  , .base (.SUB  .x5  .x31 .x17)                   -- 5:  r_src = (k - 1) - j
  , .base (.MUL  .x5  .x5  .x12)                   -- 6:  r_src * row_stride
  , .base (.SUB  .x6  .x31 .x16)                   -- 7:  c_src = (k - 1) - i
  , .base (.ADD  .x5  .x5  .x6)                    -- 8:  r_src * row_stride + c_src
  , .base (.MUL  .x5  .x5  .x14)                   -- 9:  * L
  , .base (.SLLI .x5  .x5  (3#6))                  -- 10: * 8
  , .base (.ADD  .x28 .x11 .x5)                    -- 11: src_entry
  , .base (.MUL  .x5  .x16 .x13)                   -- 12: i * k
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

theorem dualReverseWStridedCode_length : dualReverseWStridedCode.length = 31 := rfl
theorem dualReverseWStridedCode_encodable : dualReverseWStridedCode.all isEncodable = true := by decide
theorem dualReverseWStridedCode_preservesSp : codePreservesSp dualReverseWStridedCode = true := by decide

/-- Cycle budget for `dualReverseWStridedCode`. -/
def reverseWStridedCyc (k L : Nat) : Nat :=
  4 + k * (5 + k * (21 + 8 * L))

private theorem dualReverseWStrided_inner_step {regions : MemoryRegions} {image : Image}
    {base dst src row_stride k L i j : Nat} {s st : State}
    (hslice : SliceAt image base dualReverseWStridedCode)
    (hdst : BufOk regions image dst (k * k * L) true)
    (hsrc : BufOk regions image src (stridedSpan k row_stride * L) false)
    (hdisj : dst + 8 * (k * k * L) ≤ src ∨ src + 8 * (stridedSpan k row_stride * L) ≤ dst)
    (hk_ge : k ≤ row_stride) (hstride : row_stride ≤ 2 ^ 16) (hLpos : 0 < L) (hL : L < 2 ^ 20)
    (hi : i < k) (_hij : i < j) (hj : j < k)
    (hpc : st.pc = pcAt (base + 4))
    (hfull : ∀ r, IsFullCalleeSaved r → st.getReg r = s.getReg r)
    (hx10 : st.getReg .x10 = BitVec.ofNat 64 dst) (hx11 : st.getReg .x11 = BitVec.ofNat 64 src)
    (hx12 : st.getReg .x12 = BitVec.ofNat 64 row_stride) (hx13 : st.getReg .x13 = BitVec.ofNat 64 k)
    (hx14 : st.getReg .x14 = BitVec.ofNat 64 L)
    (hx16 : st.getReg .x16 = BitVec.ofNat 64 i) (hx17 : st.getReg .x17 = BitVec.ofNat 64 j)
    (hx31 : st.getReg .x31 = BitVec.ofNat 64 (k - 1))
    (hsrc_mem : ∀ a, InRange a src (src + 8 * (stridedSpan k row_stride * L)) → rdW st a = rdW s a) :
    let dstE := dst + 8 * ((i * k + j) * L)
    let srcE := src + 8 * ((((k - 1) - j) * row_stride + ((k - 1) - i)) * L)
    ∃ st' : State, GuardedRunsLe regions image st st' (21 + 8 * L) (21 + 8 * L) ∧
      st'.pc = pcAt (base + 4) ∧
      (∀ r, IsFullCalleeSaved r → st'.getReg r = s.getReg r) ∧
      st'.getReg .x10 = BitVec.ofNat 64 dst ∧ st'.getReg .x11 = BitVec.ofNat 64 src ∧
      st'.getReg .x12 = BitVec.ofNat 64 row_stride ∧ st'.getReg .x13 = BitVec.ofNat 64 k ∧
      st'.getReg .x14 = BitVec.ofNat 64 L ∧
      st'.getReg .x16 = BitVec.ofNat 64 i ∧ st'.getReg .x17 = BitVec.ofNat 64 (j + 1) ∧
      st'.getReg .x31 = BitVec.ofNat 64 (k - 1) ∧
      MemOnlyIn st st' dstE (dstE + 8 * L) ∧
      (∀ m, m < L → rdW st' (dstE + 8 * m) = rdW s (srcE + 8 * m)) := by
  dsimp only
  have hrc_span : ((k - 1) - j) * row_stride + ((k - 1) - i) + 1 ≤ stridedSpan k row_stride :=
    stridedSpan_entry_le (by omega) (by omega)
  have hsrc_idx : (((k - 1) - j) * row_stride + ((k - 1) - i)) * L + L ≤ stridedSpan k row_stride * L := by
    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right L hrc_span
  have hik_j : i * k + j < k * k := by
    have h1 : (i + 1) * k ≤ k * k := Nat.mul_le_mul_right k hi; rw [Nat.succ_mul] at h1; omega
  have hdst_idx : (i * k + j) * L + L ≤ k * k * L := by
    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right L hik_j
  have hspan_lt : stridedSpan k row_stride * L < 2 ^ 54 := by
    unfold stridedSpan
    have h1 : (k - 1) * row_stride ≤ 2 ^ 16 * 2 ^ 16 := Nat.mul_le_mul (by omega) hstride
    have h2 : ((k - 1) * row_stride + k) * L < (2 ^ 32 + 2 ^ 16) * 2 ^ 20 :=
      Nat.mul_lt_mul_of_le_of_lt (by omega) hL (by positivity)
    omega
  have hkkL : k * k * L < 2 ^ 54 := by
    have h1 : k * k ≤ 2 ^ 16 * 2 ^ 16 := Nat.mul_le_mul (by omega) (by omega)
    have h2 : k * k * L < (2 ^ 16 * 2 ^ 16) * 2 ^ 20 := Nat.mul_lt_mul_of_le_of_lt h1 hL (by positivity)
    omega
  have hlt_jk : (st.getReg .x17).toNat < (st.getReg .x13).toNat := by
    rw [hx17, hx13, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]; exact hj
  obtain ⟨t1, rt1, hp1, hm1, hr1⟩ := step_bgeu_nt_ex (regions := regions) (fetch_of_slice hslice (k := 4) (by decide) hpc) hpc hlt_jk
  obtain ⟨t2, rt2, hp2, hm2, hx5_2, hr2⟩ := step_sub_ex (regions := regions) (fetch_of_slice hslice (k := 5) (by decide) hp1) hp1 (by decide)
  obtain ⟨t3, rt3, hp3, hm3, hx5_3, hr3⟩ := step_mul_ex (regions := regions) (fetch_of_slice hslice (k := 6) (by decide) hp2) hp2 (by decide)
  obtain ⟨t4, rt4, hp4, hm4, hx6_4, hr4⟩ := step_sub_ex (regions := regions) (fetch_of_slice hslice (k := 7) (by decide) hp3) hp3 (by decide)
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
  have hx28_13 : t13.getReg .x28 = BitVec.ofNat 64 (src + 8 * ((((k - 1) - j) * row_stride + ((k - 1) - i)) * L)) := by
    rw [hr13 .x28 (by decide), hr12 .x28 (by decide), hr11 .x28 (by decide), hr10 .x28 (by decide),
        hr9 .x28 (by decide), hx28_8, hr7 .x11 (by decide), hr6 .x11 (by decide), hr5 .x11 (by decide),
        hr4 .x11 (by decide), hr3 .x11 (by decide), hr2 .x11 (by decide), hr1 .x11, hx11,
        hx5_7, hx5_6, hr5 .x14 (by decide), hr4 .x14 (by decide), hr3 .x14 (by decide),
        hr2 .x14 (by decide), hr1 .x14, hx14, hx5_5, hx6_4, hr3 .x31 (by decide), hr2 .x31 (by decide),
        hr1 .x31, hx31, hr3 .x16 (by decide), hr2 .x16 (by decide), hr1 .x16, hx16,
        hr4 .x5 (by decide), hx5_3, hr2 .x12 (by decide), hr1 .x12, hx12, hx5_2, hr1 .x31, hx31, hr1 .x17, hx17,
        smp_sub_bv (by omega) (by omega), smp_sub_bv (by omega) (by omega),
        smp_mul_bv _ _, bv64_add, smp_mul_bv _ _, slli3_eq_mul8' (by omega), bv64_add]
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
        hr8 .x13 (by decide), hr7 .x13 (by decide), hr6 .x13 (by decide), hr5 .x13 (by decide),
        hr4 .x13 (by decide), hr3 .x13 (by decide), hr2 .x13 (by decide), hr1 .x13, hx13,
        smp_mul_bv _ _, bv64_add, smp_mul_bv _ _, slli3_eq_mul8' (by omega), bv64_add]
  have hsl_cp : SliceAt image (base + 17) mpInlineCopyCode :=
    hslice.of_subslice_eq (off := 17) (by decide) rfl
  have hdst_sub : BufOk regions image (dst + 8 * ((i * k + j) * L)) L true :=
    hdst.sub (off := (i * k + j) * L) (by omega)
  have hsrc_sub : BufOk regions image (src + 8 * ((((k - 1) - j) * row_stride + ((k - 1) - i)) * L)) L false :=
    hsrc.sub (off := (((k - 1) - j) * row_stride + ((k - 1) - i)) * L) (by omega)
  have hdisj_sub : (dst + 8 * ((i * k + j) * L)) + 8 * L ≤ src + 8 * ((((k - 1) - j) * row_stride + ((k - 1) - i)) * L) ∨
      (src + 8 * ((((k - 1) - j) * row_stride + ((k - 1) - i)) * L)) + 8 * L ≤ dst + 8 * ((i * k + j) * L) := by
    rcases hdisj with h | h <;> [left; right] <;> omega
  obtain ⟨c1, rc1, hpc1, hregc1, hmemc1, hcpy⟩ :=
    smp_inline_copy_spec hsl_cp hdst_sub hsrc_sub hdisj_sub (by omega)
      (by rw [hp13]) ((hkeep13 .x14 (by decide) (by decide) (by decide) (by decide)).trans hx14) hx28_13 hx29_13'
  have hpc1' : c1.pc = pcAt (base + 26) := by rw [hpc1]
  obtain ⟨e1, re1, hpe1, hme1, hx17_e1, hre1⟩ :=
    step_addi_nat_ex (regions := regions) (fetch_of_slice hslice (k := 26) (by decide) hpc1') hpc1' (by decide)
      ((hregc1 .x17 (by decide) (by decide) (by decide) (by decide)).trans
        ((hkeep13 .x17 (by decide) (by decide) (by decide) (by decide)).trans hx17)) (by decide)
  obtain ⟨e2, re2, hpe2, hme2, hre2⟩ :=
    step_j_ex (regions := regions) (fetch_of_slice hslice (k := 27) (by decide) hpe1) hpe1
      (smp_pcAt_jl base (by omega) (by decide) (by decide))
  have hkeep_e2 : ∀ r, r ≠ .x5 → r ≠ .x6 → r ≠ .x7 → r ≠ .x17 → r ≠ .x28 → r ≠ .x29 → r ≠ .x30 →
      e2.getReg r = st.getReg r := fun r h5 h6 h7 h17 h28 h29 h30 =>
    (hre2 r).trans ((hre1 r h17).trans ((hregc1 r h5 h6 h7 h30).trans (hkeep13 r h5 h6 h28 h29)))
  have r1_13 := ((((((((((((rt1.thenDo rt2).thenDo rt3).thenDo rt4).thenDo rt5).thenDo rt6).thenDo rt7).thenDo rt8).thenDo rt9).thenDo rt10).thenDo rt11).thenDo rt12).thenDo rt13)
  have hrun := ((GuardedRunsLe.of_exact r1_13).thenDo rc1).thenDo (GuardedRunsLe.of_exact (re1.thenDo re2))
  refine ⟨e2, hrun.mono (by omega) (by omega), hpe2,
    fun r hr => by
      have hne := fullCS_ne_leaf hr
      exact (hkeep_e2 r hne.1 hne.2.1 hne.2.2.1 hne.2.2.2.2.1 hne.2.2.2.2.2.1 hne.2.2.2.2.2.2.1 hne.2.2.2.2.2.2.2.1).trans (hfull r hr),
    (hkeep_e2 .x10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx10,
    (hkeep_e2 .x11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx11,
    (hkeep_e2 .x12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx12,
    (hkeep_e2 .x13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx13,
    (hkeep_e2 .x14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx14,
    (hkeep_e2 .x16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx16,
    (hre2 .x17).trans hx17_e1,
    (hkeep_e2 .x31 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx31,
    ((MemOnlyIn.of_mem_eq hm13 _ _).trans hmemc1).trans (MemOnlyIn.of_mem_eq (hme2.trans hme1) _ _),
    fun m hm => ?_⟩
  have h1 : rdW e2 (dst + 8 * ((i * k + j) * L) + 8 * m) = rdW c1 (dst + 8 * ((i * k + j) * L) + 8 * m) := by
    unfold rdW MachineState.getMem; rw [hme2, hme1]
  have h2 : rdW t13 (src + 8 * ((((k - 1) - j) * row_stride + ((k - 1) - i)) * L) + 8 * m) =
      rdW s (src + 8 * ((((k - 1) - j) * row_stride + ((k - 1) - i)) * L) + 8 * m) :=
    (by unfold rdW MachineState.getMem; rw [hm13] : rdW t13 _ = rdW st _).trans
      (hsrc_mem _ ⟨by omega, by omega⟩)
  exact h1.trans ((hcpy m hm).trans h2)

/-- **Master Relocatable Spec for `dualReverseWStridedCode` (31 instrs, leaf, 0 scratch):**
Reads strictly upper reversed entries directly from strided host `mu_sub_ptr` (`row_stride ≥ k`),
writes dense `k × k` `W_fp` at `dst`, preserves ALL `IsFullCalleeSaved` (`sp + ra, s0..s11`),
touches ONLY `dst[0..k*k*L)`, and returns to ANY 4-byte-aligned `retPC : BitVec 64`. -/
theorem dualReverseWStrided_spec {regions : MemoryRegions} {image : Image}
    {base dst src row_stride k L : Nat} {s : State} {retPC : BitVec 64}
    (hslice : SliceAt image base dualReverseWStridedCode)
    (hdst : BufOk regions image dst (k * k * L) true)
    (hsrc : BufOk regions image src (stridedSpan k row_stride * L) false)
    (hdisj : dst + 8 * (k * k * L) ≤ src ∨ src + 8 * (stridedSpan k row_stride * L) ≤ dst)
    (hk_pos : 1 ≤ k) (hk_ge : k ≤ row_stride) (hstride : row_stride ≤ 2 ^ 16)
    (hLpos : 0 < L) (hL : L < 2 ^ 20)
    (halign : retPC.toNat % 4 = 0)
    (hpc : s.pc = pcAt base) (hra : s.getReg .x1 = retPC)
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 dst) (hx11 : s.getReg .x11 = BitVec.ofNat 64 src)
    (hx12 : s.getReg .x12 = BitVec.ofNat 64 row_stride) (hx13 : s.getReg .x13 = BitVec.ofNat 64 k)
    (hx14 : s.getReg .x14 = BitVec.ofNat 64 L) :
    ∃ sf : State, GuardedRunsLe regions image s sf (reverseWStridedCyc k L) (reverseWStridedCyc k L) ∧
      sf.pc = retPC ∧
      (∀ r, IsFullCalleeSaved r → sf.getReg r = s.getReg r) ∧
      MemOnlyIn s sf dst (dst + 8 * (k * k * L)) ∧
      (∀ i < k, ∀ j < k, i < j →
        getS sf (dst + 8 * ((i * k + j) * L)) L =
        getS s (src + 8 * (((k - 1 - j) * row_stride + (k - 1 - i)) * L)) L) := by
  have hpc0 : s.pc = pcAt (base + 0) := hpc
  obtain ⟨p1, rp1, hp1, hm1, hx31_1, hr1⟩ := step_addi_ex (regions := regions) (fetch_of_slice hslice (k := 0) (by decide) hpc0) hpc0 (by decide)
  obtain ⟨p2, rp2, hp2, hm2, hx16_2, hr2⟩ := step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 1) (by decide) hp1) hp1 (by decide)
  rw [sext12_zero] at hx16_2
  have hx31_p2 : p2.getReg .x31 = BitVec.ofNat 64 (k - 1) := by
    rw [hr2 .x31 (by decide), hx31_1, hx13, smp_addi_neg1_bv hk_pos (by omega)]
  let IInv : Nat → State → Prop := fun i st =>
    st.pc = pcAt (base + 2) ∧ (∀ r, IsFullCalleeSaved r → st.getReg r = s.getReg r) ∧
    st.getReg .x10 = BitVec.ofNat 64 dst ∧ st.getReg .x11 = BitVec.ofNat 64 src ∧
    st.getReg .x12 = BitVec.ofNat 64 row_stride ∧ st.getReg .x13 = BitVec.ofNat 64 k ∧
    st.getReg .x14 = BitVec.ofNat 64 L ∧
    st.getReg .x16 = BitVec.ofNat 64 i ∧ st.getReg .x31 = BitVec.ofNat 64 (k - 1) ∧
    MemOnlyIn s st dst (dst + 8 * (k * k * L)) ∧
    (∀ r < i, ∀ c < k, r < c →
      ∀ m < L, rdW st (dst + 8 * ((r * k + c) * L) + 8 * m) =
        rdW s (src + 8 * ((((k - 1) - c) * row_stride + ((k - 1) - r)) * L) + 8 * m))
  have hi0 : IInv 0 p2 := ⟨hp2,
    fun r hr => by have hne := fullCS_ne_leaf hr; exact (hr2 r hne.2.2.2.1).trans (hr1 r hne.2.2.2.2.2.2.2.2),
    (hr2 .x10 (by decide)).trans ((hr1 .x10 (by decide)).trans hx10),
    (hr2 .x11 (by decide)).trans ((hr1 .x11 (by decide)).trans hx11),
    (hr2 .x12 (by decide)).trans ((hr1 .x12 (by decide)).trans hx12),
    (hr2 .x13 (by decide)).trans ((hr1 .x13 (by decide)).trans hx13),
    (hr2 .x14 (by decide)).trans ((hr1 .x14 (by decide)).trans hx14),
    hx16_2, hx31_p2, MemOnlyIn.of_mem_eq (hm2.trans hm1) _ _,
    fun _ hr => absurd hr (Nat.not_lt_zero _)⟩
  have histep : ∀ i st, i < k → IInv i st →
      ∃ st', GuardedRunsLe regions image st st' (5 + k * (21 + 8 * L)) (5 + k * (21 + 8 * L)) ∧
        MemOnlyIn st st' dst (dst + 8 * (k * k * L)) ∧ IInv (i + 1) st' := by
    intro i st hi ⟨hpc_i, hcs_i, hx10_i, hx11_i, hx12_i, hx13_i, hx14_i, hx16_i, hx31_i, hmem_i, hok_i⟩
    have hlt_ik : (st.getReg .x16).toNat < (st.getReg .x13).toNat := by
      rw [hx16_i, hx13_i, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]; exact hi
    obtain ⟨b1, rb1, hpb1, hmb1, hrb1⟩ := step_bgeu_nt_ex (regions := regions) (fetch_of_slice hslice (k := 2) (by decide) hpc_i) hpc_i hlt_ik
    obtain ⟨b2, rb2, hpb2, hmb2, hx17_b2, hrb2⟩ := step_addi_nat_ex (regions := regions) (fetch_of_slice hslice (k := 3) (by decide) hpb1) hpb1 (by decide) ((hrb1 .x16).trans hx16_i) (by decide)
    let JInv : Nat → State → Prop := fun d u =>
      u.pc = pcAt (base + 4) ∧ (∀ r, IsFullCalleeSaved r → u.getReg r = s.getReg r) ∧
      u.getReg .x10 = BitVec.ofNat 64 dst ∧ u.getReg .x11 = BitVec.ofNat 64 src ∧
      u.getReg .x12 = BitVec.ofNat 64 row_stride ∧ u.getReg .x13 = BitVec.ofNat 64 k ∧
      u.getReg .x14 = BitVec.ofNat 64 L ∧
      u.getReg .x16 = BitVec.ofNat 64 i ∧ u.getReg .x17 = BitVec.ofNat 64 (i + 1 + d) ∧
      u.getReg .x31 = BitVec.ofNat 64 (k - 1) ∧
      MemOnlyIn s u dst (dst + 8 * (k * k * L)) ∧
      (∀ r < i, ∀ c < k, r < c →
        ∀ m < L, rdW u (dst + 8 * ((r * k + c) * L) + 8 * m) =
          rdW s (src + 8 * ((((k - 1) - c) * row_stride + ((k - 1) - r)) * L) + 8 * m)) ∧
      (∀ c, i < c → c < i + 1 + d →
        ∀ m < L, rdW u (dst + 8 * ((i * k + c) * L) + 8 * m) =
          rdW s (src + 8 * ((((k - 1) - c) * row_stride + ((k - 1) - i)) * L) + 8 * m))
    have hj0 : JInv 0 b2 := ⟨hpb2,
      fun r hr => (hrb2 r (fullCS_ne_leaf hr).2.2.2.2.1).trans ((hrb1 r).trans (hcs_i r hr)),
      (hrb2 .x10 (by decide)).trans ((hrb1 .x10).trans hx10_i),
      (hrb2 .x11 (by decide)).trans ((hrb1 .x11).trans hx11_i),
      (hrb2 .x12 (by decide)).trans ((hrb1 .x12).trans hx12_i),
      (hrb2 .x13 (by decide)).trans ((hrb1 .x13).trans hx13_i),
      (hrb2 .x14 (by decide)).trans ((hrb1 .x14).trans hx14_i),
      (hrb2 .x16 (by decide)).trans ((hrb1 .x16).trans hx16_i),
      by rw [hx17_b2, Nat.add_zero],
      (hrb2 .x31 (by decide)).trans ((hrb1 .x31).trans hx31_i),
      hmem_i.trans (MemOnlyIn.of_mem_eq (hmb2.trans hmb1) _ _),
      fun r hr c hc hrc m hm => (by unfold rdW MachineState.getMem; rw [hmb2, hmb1] : rdW b2 _ = rdW st _).trans (hok_i r hr c hc hrc m hm),
      fun _ h1 h2 => absurd h2 (by omega)⟩
    have hjstep : ∀ d u, d < k - (i + 1) → JInv d u →
        ∃ u', GuardedRunsLe regions image u u' (21 + 8 * L) (21 + 8 * L) ∧
          MemOnlyIn u u' dst (dst + 8 * (k * k * L)) ∧ JInv (d + 1) u' := by
      intro d u hd ⟨hpc_u, hcs_u, h10, h11, h12, h13, h14, h16, h17, h31, hms_u, hprev, hcur⟩
      have hjlt : i + 1 + d < k := by omega
      have hsrc_u : ∀ a, InRange a src (src + 8 * (stridedSpan k row_stride * L)) → rdW u a = rdW s a := fun a ⟨ha1, ha2⟩ =>
        hms_u.rdW_eq (by have := hsrc.lt_pow64; omega) (by rcases hdisj with h | h <;> omega)
      obtain ⟨u', ru', hpc', hcs', h10', h11', h12', h13', h14', h16', h17', h31', hmem', hcpy'⟩ :=
        dualReverseWStrided_inner_step hslice hdst hsrc hdisj hk_ge hstride hLpos hL hi (by omega) hjlt
          hpc_u hcs_u h10 h11 h12 h13 h14 h16 h17 h31 hsrc_u
      change MemOnlyIn u u' (dst + 8 * ((i * k + (i + 1 + d)) * L)) (dst + 8 * ((i * k + (i + 1 + d)) * L) + 8 * L) at hmem'
      have hidx : ((i * k + (i + 1 + d)) + 1) * L ≤ k * k * L := by
        have h1 : (i + 1) * k ≤ k * k := Nat.mul_le_mul_right k hi
        rw [Nat.succ_mul] at h1
        exact Nat.mul_le_mul_right L (by omega)
      rw [Nat.succ_mul] at hidx
      have hmem_dst : MemOnlyIn u u' dst (dst + 8 * (k * k * L)) := hmem'.mono (by omega) (by omega)
      refine ⟨u', ru', hmem_dst, hpc', hcs', h10', h11', h12', h13', h14', h16',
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
    obtain ⟨u3, rjloop, hmj, hpc3, hcs3, h10_3, h11_3, h12_3, h13_3, h14_3, h16_3, h17_3, h31_3, hms_3, hprev3, hcur3⟩ :=
      GuardedRunsLe.loop_up (R := fun a b => MemOnlyIn a b dst (dst + 8 * (k * k * L)))
        (fun u => MemOnlyIn.refl u _ _) (fun _ _ _ => MemOnlyIn.trans) (k - (i + 1)) hjstep hj0
    have hge_j : (u3.getReg .x13).toNat ≤ (u3.getReg .x17).toNat := by
      rw [h17_3, h13_3, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]; omega
    obtain ⟨e1, re1, hpe1, hme1, hre1⟩ := step_bgeu_taken_ex (regions := regions) (fetch_of_slice hslice (k := 4) (by decide) hpc3) hpc3 hge_j (smp_pcAt_br base (by omega) (by decide) (by decide))
    obtain ⟨e2, re2, hpe2, hme2, hx16_e2, hre2⟩ := step_addi_nat_ex (regions := regions) (fetch_of_slice hslice (k := 28) (by decide) hpe1) hpe1 (by decide) ((hre1 .x16).trans h16_3) (by decide)
    obtain ⟨e3, re3, hpe3, hme3, hre3⟩ := step_j_ex (regions := regions) (fetch_of_slice hslice (k := 29) (by decide) hpe2) hpe2 (smp_pcAt_jl base (by omega) (by decide) (by decide))
    have hcyc_le : (k - (i + 1)) * (21 + 8 * L) ≤ k * (21 + 8 * L) := Nat.mul_le_mul_right _ (by omega)
    have hrun := ((GuardedRunsLe.of_exact (rb1.thenDo rb2)).thenDo rjloop).thenDo (GuardedRunsLe.of_exact ((re1.thenDo re2).thenDo re3))
    have hm_e : e3.mem = u3.mem := hme3.trans (hme2.trans hme1)
    refine ⟨e3, hrun.mono (by omega) (by omega),
      ((MemOnlyIn.of_mem_eq (hmb2.trans hmb1) _ _).trans hmj).trans (MemOnlyIn.of_mem_eq hm_e _ _),
      hpe3,
      fun r hr => (hre3 r).trans ((hre2 r (fullCS_ne_leaf hr).2.2.2.1).trans ((hre1 r).trans (hcs3 r hr))),
      (hre3 .x10).trans ((hre2 .x10 (by decide)).trans ((hre1 .x10).trans h10_3)),
      (hre3 .x11).trans ((hre2 .x11 (by decide)).trans ((hre1 .x11).trans h11_3)),
      (hre3 .x12).trans ((hre2 .x12 (by decide)).trans ((hre1 .x12).trans h12_3)),
      (hre3 .x13).trans ((hre2 .x13 (by decide)).trans ((hre1 .x13).trans h13_3)),
      (hre3 .x14).trans ((hre2 .x14 (by decide)).trans ((hre1 .x14).trans h14_3)),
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
  obtain ⟨p3, riloop, _, hp3, hcs3, _, _, _, hx13_3, _, hx16_3, _, hms_3, hok3⟩ :=
    GuardedRunsLe.loop_up (R := fun a b => MemOnlyIn a b dst (dst + 8 * (k * k * L)))
      (fun u => MemOnlyIn.refl u _ _) (fun _ _ _ => MemOnlyIn.trans) k histep hi0
  have hge_i : (p3.getReg .x13).toNat ≤ (p3.getReg .x16).toNat := by
    rw [hx16_3, hx13_3, bv64_toNat_eq (by omega)]
  obtain ⟨p4, rp4, hp4, hm4, hr4⟩ := step_bgeu_taken_ex (regions := regions) (fetch_of_slice hslice (k := 2) (by decide) hp3) hp3 hge_i (smp_pcAt_br base (by omega) (by decide) (by decide))
  obtain ⟨sf, rsf, hpf, hmf, hrf⟩ :=
    step_ret_pc_ex (regions := regions) (fetch_of_slice hslice (k := 30) (by decide) hp4) hp4
      ((hr4 .x1).trans ((hcs3 .x1 (Or.inr (Or.inl rfl))).trans hra)) halign
  have hrun := ((GuardedRunsLe.of_exact (rp1.thenDo rp2)).thenDo riloop).thenDo (GuardedRunsLe.of_exact (rp4.thenDo rsf))
  refine ⟨sf, hrun.mono (by unfold reverseWStridedCyc; omega) (by unfold reverseWStridedCyc; omega),
    hpf, fun r hr => (hrf r).trans ((hr4 r).trans (hcs3 r hr)),
    hms_3.trans (MemOnlyIn.of_mem_eq (hmf.trans hm4) _ _), ?_⟩
  intro i hi j hj hij
  exact getS_congr_ptr fun m hm =>
    (by unfold rdW MachineState.getMem; rw [hmf, hm4] : rdW sf _ = rdW p3 _).trans (hok3 i hi j hj hij m hm)

-- =====================================================================
-- Section 2: Zero-Copy Strided `dualPrepULoStridedCode` (66 instrs)
-- =====================================================================

/-- Descriptor layout for `dualPrepULoStridedCode` (`8` dwords at `desc_ptr`):
`[k, L_hi, L_lo, sh, u_hi_ptr, u_lo_ptr, save_ptr, row_stride_hi]`. -/
structure PrepULoStridedDesc where
  desc_ptr      : Nat
  k             : Nat
  L_hi          : Nat
  L_lo          : Nat
  sh            : Nat
  u_hi_ptr      : Nat
  u_lo_ptr      : Nat
  save_ptr      : Nat
  row_stride_hi : Nat
  deriving DecidableEq, Repr

namespace PrepULoStridedDesc

def ModRange (d : PrepULoStridedDesc) (a : Nat) : Prop :=
  InRange a d.u_lo_ptr (d.u_lo_ptr + 8 * (d.k * d.k * d.L_lo)) ∨
  InRange a d.save_ptr (d.save_ptr + 56)

structure Matches (d : PrepULoStridedDesc) (s : State) : Prop where
  hk         : rdW s (d.desc_ptr + 0)  = BitVec.ofNat 64 d.k
  hLhi       : rdW s (d.desc_ptr + 8)  = BitVec.ofNat 64 d.L_hi
  hLlo       : rdW s (d.desc_ptr + 16) = BitVec.ofNat 64 d.L_lo
  hsh        : rdW s (d.desc_ptr + 24) = BitVec.ofNat 64 d.sh
  huhi_ptr   : rdW s (d.desc_ptr + 32) = BitVec.ofNat 64 d.u_hi_ptr
  hulo_ptr   : rdW s (d.desc_ptr + 40) = BitVec.ofNat 64 d.u_lo_ptr
  hsave_ptr  : rdW s (d.desc_ptr + 48) = BitVec.ofNat 64 d.save_ptr
  hstride_hi : rdW s (d.desc_ptr + 56) = BitVec.ofNat 64 d.row_stride_hi

structure Ok (d : PrepULoStridedDesc) (regions : MemoryRegions) (image : Image) : Prop where
  hk_ge      : d.k ≤ d.row_stride_hi
  hstride_b  : d.row_stride_hi ≤ 2 ^ 16
  hLlo_pos   : 0 < d.L_lo
  hfit_in    : d.sh + d.L_lo ≤ d.L_hi
  hLhi_bound : d.L_hi < 2 ^ 20
  hdesc      : BufOk regions image d.desc_ptr 8 false
  huhi       : BufOk regions image d.u_hi_ptr (stridedSpan d.k d.row_stride_hi * d.L_hi) false
  hulo       : BufOk regions image d.u_lo_ptr (d.k * d.k * d.L_lo) true
  hsave      : BufOk regions image d.save_ptr 7 true
  hdisj_dh   : d.u_lo_ptr + 8 * (d.k * d.k * d.L_lo) ≤ d.desc_ptr ∨ d.desc_ptr + 64 ≤ d.u_lo_ptr
  hdisj_ds   : d.save_ptr + 56 ≤ d.desc_ptr ∨ d.desc_ptr + 64 ≤ d.save_ptr
  hdisj_lh   : d.u_lo_ptr + 8 * (d.k * d.k * d.L_lo) ≤ d.u_hi_ptr ∨
                 d.u_hi_ptr + 8 * (stridedSpan d.k d.row_stride_hi * d.L_hi) ≤ d.u_lo_ptr
  hdisj_sh   : d.save_ptr + 56 ≤ d.u_hi_ptr ∨
                 d.u_hi_ptr + 8 * (stridedSpan d.k d.row_stride_hi * d.L_hi) ≤ d.save_ptr
  hdisj_ls   : d.u_lo_ptr + 8 * (d.k * d.k * d.L_lo) ≤ d.save_ptr ∨ d.save_ptr + 56 ≤ d.u_lo_ptr

end PrepULoStridedDesc

/-- Main body of `dualPrepULoStridedCode` (45 instrs); `biRoundShiftWordsCode` sits at offset `45`. -/
def dualPrepULoStridedMainCode : List Instruction :=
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
  , .base (.BGEU .x19 .x18 (relBranchOff 13 37))        -- 13: if i >= k goto 37
  , .base (.ADDI .x20 .x19 (1 : BitVec 12))             -- 14: s4 = j = i + 1
  , .base (.BGEU .x20 .x18 (relBranchOff 15 35))        -- 15: if j >= k goto 35
  , .base (.MUL  .x5  .x19 .x18)                        -- 16: i * k
  , .base (.ADD  .x5  .x5  .x20)                        -- 17: i * k + j
  , .base (.MUL  .x6  .x5  .x21)                        -- 18: (i*k+j) * L_lo
  , .base (.SLLI .x6  .x6  (3#6))                       -- 19: * 8
  , .base (.LD   .x7  .x8  (BitVec.ofNat 12 40))        -- 20: u_lo_ptr
  , .base (.ADD  .x10 .x7  .x6)                         -- 21: u_lo_entry
  , .base (.LD   .x6  .x8  (BitVec.ofNat 12 56))        -- 22: row_stride_hi = desc[7]
  , .base (.MUL  .x5  .x19 .x6)                         -- 23: i * row_stride_hi
  , .base (.ADD  .x5  .x5  .x20)                        -- 24: i * row_stride_hi + j
  , .base (.LD   .x6  .x8  (BitVec.ofNat 12 8))         -- 25: L_hi
  , .base (.MUL  .x5  .x5  .x6)                         -- 26: (i*row_stride_hi+j) * L_hi
  , .base (.SLLI .x5  .x5  (3#6))                       -- 27: * 8
  , .base (.LD   .x7  .x8  (BitVec.ofNat 12 32))        -- 28: u_hi_ptr
  , .base (.ADD  .x11 .x7  .x5)                         -- 29: u_hi_entry
  , .base (.LD   .x12 .x8  (BitVec.ofNat 12 24))        -- 30: sh
  , .base (.ADDI .x13 .x21 (0 : BitVec 12))             -- 31: L_lo
  , .base (.JAL  .x1  (relJalOff 32 45))                -- 32: biRoundShiftWords
  , .base (.ADDI .x20 .x20 (1 : BitVec 12))             -- 33: j++
  , .base (.JAL  .x0  (relJalOff 34 15))                -- 34: goto 15
  , .base (.ADDI .x19 .x19 (1 : BitVec 12))             -- 35: i++
  , .base (.JAL  .x0  (relJalOff 36 13))                -- 36: goto 13
  , .base (.LD   .x1  .x9  (BitVec.ofNat 12 0))         -- 37: restore ra
  , .base (.LD   .x8  .x9  (BitVec.ofNat 12 8))         -- 38: restore s0
  , .base (.LD   .x18 .x9  (BitVec.ofNat 12 24))        -- 39: restore s2
  , .base (.LD   .x19 .x9  (BitVec.ofNat 12 32))        -- 40: restore s3
  , .base (.LD   .x20 .x9  (BitVec.ofNat 12 40))        -- 41: restore s4
  , .base (.LD   .x21 .x9  (BitVec.ofNat 12 48))        -- 42: restore s5
  , .base (.LD   .x9  .x9  (BitVec.ofNat 12 16))        -- 43: restore s1
  , .base (.JALR .x0  .x1  (0 : BitVec 12))             -- 44: ret
  ]

/-- Full relocatable strided `U_hi → U_lo` rounding kernel (66 instrs = 45 main + 21 `biRoundShiftWordsCode`). -/
def dualPrepULoStridedCode : List Instruction :=
  dualPrepULoStridedMainCode ++ biRoundShiftWordsCode

theorem dualPrepULoStridedMainCode_length : dualPrepULoStridedMainCode.length = 45 := rfl
theorem dualPrepULoStridedCode_length : dualPrepULoStridedCode.length = 66 := rfl
theorem dualPrepULoStridedMainCode_encodable : dualPrepULoStridedMainCode.all isEncodable = true := by decide
theorem dualPrepULoStridedCode_encodable : dualPrepULoStridedCode.all isEncodable = true := by
  unfold dualPrepULoStridedCode
  simp only [List.all_append, dualPrepULoStridedMainCode_encodable, biRoundShiftWordsCode_encodable, Bool.and_self]
theorem dualPrepULoStridedCode_preservesSp : codePreservesSp dualPrepULoStridedCode = true := by
  unfold dualPrepULoStridedCode
  exact codePreservesSp_append (by decide) (by decide)

/-- Cycle budget for `dualPrepULoStridedCode`. -/
def prepULoStridedCyc (k L_lo : Nat) : Nat :=
  22 + k * (5 + k * (36 + 10 * L_lo))

private def PrepStridedSaved (r : Reg) : Prop :=
  IsFullCalleeSaved r ∧ r ≠ .x1 ∧ r ≠ .x8 ∧ r ≠ .x9 ∧ r ≠ .x18 ∧ r ≠ .x19 ∧ r ≠ .x20 ∧ r ≠ .x21

private theorem prepStridedSaved_notTemp {r : Reg} (h : PrepStridedSaved r) :
    IsNotTemp r ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x13 := by
  rcases h.1 with rfl | hcs
  · decide
  · rcases hcs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      decide

private theorem prepULoStrided_inner_step {regions : MemoryRegions} {image : Image}
    {base i j : Nat} {d : PrepULoStridedDesc} {s0 st : State}
    (hslice : SliceAt image base dualPrepULoStridedCode)
    (hok : d.Ok regions image) (hdesc : d.Matches s0)
    (hbase : 0x1000 + 4 * (base + dualPrepULoStridedCode.length) < 2 ^ 64)
    (hi : i < d.k) (_hij : i < j) (hj : j < d.k)
    (hlo_fit : -(2 ^ (64 * d.L_lo - 1) : Int) ≤
      roundShiftWords (getS s0 (d.u_hi_ptr + 8 * ((i * d.row_stride_hi + j) * d.L_hi)) d.L_hi) d.sh)
    (hhi_fit : roundShiftWords (getS s0 (d.u_hi_ptr + 8 * ((i * d.row_stride_hi + j) * d.L_hi)) d.L_hi) d.sh <
      (2 ^ (64 * d.L_lo - 1) : Int))
    (hpc : st.pc = pcAt (base + 15))
    (hmem0 : MemExcept s0 st d.ModRange)
    (hcs_save : ∀ r, PrepStridedSaved r → st.getReg r = s0.getReg r)
    (hs0 : st.getReg .x8 = BitVec.ofNat 64 d.desc_ptr)
    (hs1 : st.getReg .x9 = BitVec.ofNat 64 d.save_ptr)
    (hs2 : st.getReg .x18 = BitVec.ofNat 64 d.k)
    (hs3 : st.getReg .x19 = BitVec.ofNat 64 i)
    (hs4 : st.getReg .x20 = BitVec.ofNat 64 j)
    (hs5 : st.getReg .x21 = BitVec.ofNat 64 d.L_lo) :
    let loE := d.u_lo_ptr + 8 * ((i * d.k + j) * d.L_lo)
    let hiE := d.u_hi_ptr + 8 * ((i * d.row_stride_hi + j) * d.L_hi)
    ∃ st' : State, GuardedRunsLe regions image st st' (36 + 10 * d.L_lo) (36 + 10 * d.L_lo) ∧
      st'.pc = pcAt (base + 15) ∧
      MemOnlyIn st st' loE (loE + 8 * d.L_lo) ∧
      (∀ r, PrepStridedSaved r → st'.getReg r = s0.getReg r) ∧
      st'.getReg .x8 = BitVec.ofNat 64 d.desc_ptr ∧
      st'.getReg .x9 = BitVec.ofNat 64 d.save_ptr ∧
      st'.getReg .x18 = BitVec.ofNat 64 d.k ∧
      st'.getReg .x19 = BitVec.ofNat 64 i ∧
      st'.getReg .x20 = BitVec.ofNat 64 (j + 1) ∧
      st'.getReg .x21 = BitVec.ofNat 64 d.L_lo ∧
      getS st' loE d.L_lo = roundShiftWords (getS s0 hiE d.L_hi) d.sh := by
  dsimp only
  have hsl_m : SliceAt image base dualPrepULoStridedMainCode := hslice.left
  have hsl_rs : SliceAt image (base + 45) biRoundShiftWordsCode := by
    have h := hslice.right; rw [dualPrepULoStridedMainCode_length] at h; exact h
  have hk_ge := hok.hk_ge; have hsb := hok.hstride_b
  have hLhi_b := hok.hLhi_bound; have hfit := hok.hfit_in; have hLlo_p := hok.hLlo_pos
  have hik_j : i * d.k + j < d.k * d.k := by
    have h1 : (i + 1) * d.k ≤ d.k * d.k := Nat.mul_le_mul_right d.k hi; rw [Nat.succ_mul] at h1; omega
  have hlo_idx : (i * d.k + j) * d.L_lo + d.L_lo ≤ d.k * d.k * d.L_lo := by
    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right d.L_lo hik_j
  have hhi_idx : (i * d.row_stride_hi + j) * d.L_hi + d.L_hi ≤ stridedSpan d.k d.row_stride_hi * d.L_hi := by
    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right d.L_hi (stridedSpan_entry_le hi hj)
  have hspan_hi : stridedSpan d.k d.row_stride_hi * d.L_hi < 2 ^ 54 := by
    unfold stridedSpan
    have h1 : (d.k - 1) * d.row_stride_hi ≤ 2 ^ 16 * 2 ^ 16 := Nat.mul_le_mul (by omega) hsb
    have h2 : ((d.k - 1) * d.row_stride_hi + d.k) * d.L_hi < (2 ^ 32 + 2 ^ 16) * 2 ^ 20 :=
      Nat.mul_lt_mul_of_le_of_lt (by omega) hLhi_b (by positivity)
    omega
  have hkk_lo : d.k * d.k * d.L_lo < 2 ^ 54 := by
    have h1 : d.k * d.k ≤ 2 ^ 16 * 2 ^ 16 := Nat.mul_le_mul (by omega) (by omega)
    have h2 : d.k * d.k * d.L_lo < (2 ^ 16 * 2 ^ 16) * 2 ^ 20 := Nat.mul_lt_mul_of_le_of_lt h1 (by omega) (by positivity)
    omega
  have hdesc_st : ∀ idx, idx < 8 → rdW st (d.desc_ptr + 8 * idx) = rdW s0 (d.desc_ptr + 8 * idx) := fun idx hidx =>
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
  have had56 : t7.getReg .x8 + signExtend12 (BitVec.ofNat 12 56) = BitVec.ofNat 64 (d.desc_ptr + 8 * 7) := by
    rw [hr7 .x8 (by decide), hr6 .x8 (by decide), hr5 .x8 (by decide), hr4 .x8 (by decide), hr3 .x8 (by decide),
        hr2 .x8 (by decide), hr1 .x8, hs0, show signExtend12 (BitVec.ofNat 12 56) = BitVec.ofNat 64 56 by decide, bv64_add]
  obtain ⟨t8, rt8, hp8, hm8, hx6_8, hr8⟩ := step_ld_buf_ex (regions := regions) (fetch_of_slice hsl_m (k := 22) (by decide) hp7) hp7 hok.hdesc (by decide) had56 (by decide)
  obtain ⟨t9, rt9, hp9, hm9, hx5_9, hr9⟩ := step_mul_ex (regions := regions) (fetch_of_slice hsl_m (k := 23) (by decide) hp8) hp8 (by decide)
  obtain ⟨t10, rt10, hp10, hm10, hx5_10, hr10⟩ := step_add_ex (regions := regions) (fetch_of_slice hsl_m (k := 24) (by decide) hp9) hp9 (by decide)
  have had8 : t10.getReg .x8 + signExtend12 (BitVec.ofNat 12 8) = BitVec.ofNat 64 (d.desc_ptr + 8 * 1) := by
    rw [hr10 .x8 (by decide), hr9 .x8 (by decide), hr8 .x8 (by decide), hr7 .x8 (by decide), hr6 .x8 (by decide),
        hr5 .x8 (by decide), hr4 .x8 (by decide), hr3 .x8 (by decide), hr2 .x8 (by decide), hr1 .x8, hs0,
        show signExtend12 (BitVec.ofNat 12 8) = BitVec.ofNat 64 8 by decide, bv64_add]
  obtain ⟨t11, rt11, hp11, hm11, hx6_11, hr11⟩ := step_ld_buf_ex (regions := regions) (fetch_of_slice hsl_m (k := 25) (by decide) hp10) hp10 hok.hdesc (by decide) had8 (by decide)
  obtain ⟨t12, rt12, hp12, hm12, hx5_12, hr12⟩ := step_mul_ex (regions := regions) (fetch_of_slice hsl_m (k := 26) (by decide) hp11) hp11 (by decide)
  obtain ⟨t13, rt13, hp13, hm13, hx5_13, hr13⟩ := step_slli_ex (regions := regions) (fetch_of_slice hsl_m (k := 27) (by decide) hp12) hp12 (by decide)
  have had32 : t13.getReg .x8 + signExtend12 (BitVec.ofNat 12 32) = BitVec.ofNat 64 (d.desc_ptr + 8 * 4) := by
    rw [hr13 .x8 (by decide), hr12 .x8 (by decide), hr11 .x8 (by decide), hr10 .x8 (by decide), hr9 .x8 (by decide),
        hr8 .x8 (by decide), hr7 .x8 (by decide), hr6 .x8 (by decide), hr5 .x8 (by decide), hr4 .x8 (by decide),
        hr3 .x8 (by decide), hr2 .x8 (by decide), hr1 .x8, hs0,
        show signExtend12 (BitVec.ofNat 12 32) = BitVec.ofNat 64 32 by decide, bv64_add]
  obtain ⟨t14, rt14, hp14, hm14, hx7_14, hr14⟩ := step_ld_buf_ex (regions := regions) (fetch_of_slice hsl_m (k := 28) (by decide) hp13) hp13 hok.hdesc (by decide) had32 (by decide)
  obtain ⟨t15, rt15, hp15, hm15, hx11_15, hr15⟩ := step_add_ex (regions := regions) (fetch_of_slice hsl_m (k := 29) (by decide) hp14) hp14 (by decide)
  have had24 : t15.getReg .x8 + signExtend12 (BitVec.ofNat 12 24) = BitVec.ofNat 64 (d.desc_ptr + 8 * 3) := by
    rw [hr15 .x8 (by decide), hr14 .x8 (by decide), hr13 .x8 (by decide), hr12 .x8 (by decide), hr11 .x8 (by decide),
        hr10 .x8 (by decide), hr9 .x8 (by decide), hr8 .x8 (by decide), hr7 .x8 (by decide), hr6 .x8 (by decide),
        hr5 .x8 (by decide), hr4 .x8 (by decide), hr3 .x8 (by decide), hr2 .x8 (by decide), hr1 .x8, hs0,
        show signExtend12 (BitVec.ofNat 12 24) = BitVec.ofNat 64 24 by decide, bv64_add]
  obtain ⟨t16, rt16, hp16, hm16, hx12_16, hr16⟩ := step_ld_buf_ex (regions := regions) (fetch_of_slice hsl_m (k := 30) (by decide) hp15) hp15 hok.hdesc (by decide) had24 (by decide)
  obtain ⟨t17, rt17, hp17, hm17, hx13_17, hr17⟩ := step_mv_ex (regions := regions) (fetch_of_slice hsl_m (k := 31) (by decide) hp16) hp16 (by decide)
  obtain ⟨t18, rt18, hp18, hm18, hx1_18, hr18⟩ :=
    step_jal_ex (regions := regions) (fetch_of_slice hsl_m (k := 32) (by decide) hp17) hp17
      (smp_pcAt_jl base (by omega) (by decide) (by decide)) (by decide)
  have hm18 : t18.mem = st.mem :=
    hm18.trans (hm17.trans (hm16.trans (hm15.trans (hm14.trans (hm13.trans (hm12.trans (hm11.trans
      (hm10.trans (hm9.trans (hm8.trans (hm7.trans (hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1))))))))))))))))
  have hcs18 : ∀ r, IsFullCalleeSaved r → r ≠ .x1 → t18.getReg r = st.getReg r := fun r hr h1 => by
    have hne : IsNotTemp r ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x13 := by
      rcases hr with rfl | hcs
      · decide
      · rcases hcs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact (hr18 r h1).trans ((hr17 r hne.2.2.2.2).trans ((hr16 r hne.2.2.2.1).trans ((hr15 r hne.2.2.1).trans
      ((hr14 r hne.1.2.2.1).trans ((hr13 r hne.1.1).trans ((hr12 r hne.1.1).trans ((hr11 r hne.1.2.1).trans
        ((hr10 r hne.1.1).trans ((hr9 r hne.1.1).trans ((hr8 r hne.1.2.1).trans ((hr7 r hne.2.1).trans
          ((hr6 r hne.1.2.2.1).trans ((hr5 r hne.1.2.1).trans ((hr4 r hne.1.2.1).trans ((hr3 r hne.1.1).trans
            ((hr2 r hne.1.1).trans (hr1 r)))))))))))))))))
  have hx10_18 : t18.getReg .x10 = BitVec.ofNat 64 (d.u_lo_ptr + 8 * ((i * d.k + j) * d.L_lo)) := by
    rw [hr18 .x10 (by decide), hr17 .x10 (by decide), hr16 .x10 (by decide), hr15 .x10 (by decide),
        hr14 .x10 (by decide), hr13 .x10 (by decide), hr12 .x10 (by decide), hr11 .x10 (by decide),
        hr10 .x10 (by decide), hr9 .x10 (by decide), hr8 .x10 (by decide), hx10_7, hx7_6, hr6 .x6 (by decide),
        hx6_5, hx6_4, hx5_3, hx5_2, hr1 .x19, hs3, hr1 .x18, hs2, hr2 .x20 (by decide), hr1 .x20, hs4,
        hr3 .x21 (by decide), hr2 .x21 (by decide), hr1 .x21, hs5, smp_mul_bv _ _, bv64_add, smp_mul_bv _ _,
        slli3_eq_mul8' (by omega)]
    have hulo_rd : rdW t5 (d.desc_ptr + 8 * 5) = BitVec.ofNat 64 d.u_lo_ptr :=
      (by unfold rdW MachineState.getMem; rw [hm5, hm4, hm3, hm2, hm1] : rdW t5 _ = rdW st _).trans
        ((hdesc_st 5 (by decide)).trans hdesc.hulo_ptr)
    rw [hulo_rd, bv64_add]
  have hx11_18 : t18.getReg .x11 = BitVec.ofNat 64 (d.u_hi_ptr + 8 * ((i * d.row_stride_hi + j) * d.L_hi)) := by
    have hstr_rd : rdW t7 (d.desc_ptr + 8 * 7) = BitVec.ofNat 64 d.row_stride_hi :=
      (by unfold rdW MachineState.getMem; rw [hm7, hm6, hm5, hm4, hm3, hm2, hm1] : rdW t7 _ = rdW st _).trans
        ((hdesc_st 7 (by decide)).trans hdesc.hstride_hi)
    have hlhi_rd : rdW t10 (d.desc_ptr + 8 * 1) = BitVec.ofNat 64 d.L_hi :=
      (by unfold rdW MachineState.getMem; rw [hm10, hm9, hm8, hm7, hm6, hm5, hm4, hm3, hm2, hm1] : rdW t10 _ = rdW st _).trans
        ((hdesc_st 1 (by decide)).trans hdesc.hLhi)
    have huhi_rd : rdW t13 (d.desc_ptr + 8 * 4) = BitVec.ofNat 64 d.u_hi_ptr :=
      (by unfold rdW MachineState.getMem; rw [hm13, hm12, hm11, hm10, hm9, hm8, hm7, hm6, hm5, hm4, hm3, hm2, hm1] : rdW t13 _ = rdW st _).trans
        ((hdesc_st 4 (by decide)).trans hdesc.huhi_ptr)
    rw [hr18 .x11 (by decide), hr17 .x11 (by decide), hr16 .x11 (by decide), hx11_15, hx7_14, huhi_rd,
        hr14 .x5 (by decide), hx5_13, hx5_12, hr11 .x5 (by decide), hx5_10, hx5_9,
        hr8 .x19 (by decide), hr7 .x19 (by decide), hr6 .x19 (by decide), hr5 .x19 (by decide),
        hr4 .x19 (by decide), hr3 .x19 (by decide), hr2 .x19 (by decide), hr1 .x19, hs3,
        hx6_8, hstr_rd,
        hr9 .x20 (by decide), hr8 .x20 (by decide), hr7 .x20 (by decide), hr6 .x20 (by decide),
        hr5 .x20 (by decide), hr4 .x20 (by decide), hr3 .x20 (by decide), hr2 .x20 (by decide), hr1 .x20, hs4,
        hx6_11, hlhi_rd, smp_mul_bv _ _, bv64_add, smp_mul_bv _ _, slli3_eq_mul8' (by omega), bv64_add]
  have hx12_18 : t18.getReg .x12 = BitVec.ofNat 64 d.sh := by
    rw [hr18 .x12 (by decide), hr17 .x12 (by decide), hx12_16]
    exact (by unfold rdW MachineState.getMem; rw [hm15, hm14, hm13, hm12, hm11, hm10, hm9, hm8, hm7, hm6, hm5, hm4, hm3, hm2, hm1] : rdW t15 _ = rdW st _).trans
      ((hdesc_st 3 (by decide)).trans hdesc.hsh)
  have hx13_18 : t18.getReg .x13 = BitVec.ofNat 64 d.L_lo := by
    rw [hr18 .x13 (by decide), hx13_17]
    exact (hr16 .x21 (by decide)).trans ((hr15 .x21 (by decide)).trans ((hr14 .x21 (by decide)).trans
      ((hr13 .x21 (by decide)).trans ((hr12 .x21 (by decide)).trans ((hr11 .x21 (by decide)).trans
        ((hr10 .x21 (by decide)).trans ((hr9 .x21 (by decide)).trans ((hr8 .x21 (by decide)).trans
          ((hr7 .x21 (by decide)).trans ((hr6 .x21 (by decide)).trans ((hr5 .x21 (by decide)).trans
            ((hr4 .x21 (by decide)).trans ((hr3 .x21 (by decide)).trans ((hr2 .x21 (by decide)).trans ((hr1 .x21).trans hs5)))))))))))))))
  have huhi_t18 : getS t18 (d.u_hi_ptr + 8 * ((i * d.row_stride_hi + j) * d.L_hi)) d.L_hi =
      getS s0 (d.u_hi_ptr + 8 * ((i * d.row_stride_hi + j) * d.L_hi)) d.L_hi :=
    getS_congr_ptr fun m hm =>
      (by unfold rdW MachineState.getMem; rw [hm18] : rdW t18 _ = rdW st _).trans
        (hmem0.rdW_eq (by have := hok.huhi.lt_pow64; omega) (by
          rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
          · rcases hok.hdisj_lh with h | h <;> omega
          · rcases hok.hdisj_sh with h | h <;> omega))
  have hlo_buf : BufOk regions image (d.u_lo_ptr + 8 * ((i * d.k + j) * d.L_lo)) d.L_lo true :=
    hok.hulo.sub (off := (i * d.k + j) * d.L_lo) (by omega)
  have hhi_buf : BufOk regions image (d.u_hi_ptr + 8 * ((i * d.row_stride_hi + j) * d.L_hi)) d.L_hi false :=
    hok.huhi.sub (off := (i * d.row_stride_hi + j) * d.L_hi) (by omega)
  have hdisj_e : (d.u_lo_ptr + 8 * ((i * d.k + j) * d.L_lo)) + 8 * d.L_lo ≤ d.u_hi_ptr + 8 * ((i * d.row_stride_hi + j) * d.L_hi) ∨
      (d.u_hi_ptr + 8 * ((i * d.row_stride_hi + j) * d.L_hi)) + 8 * d.L_hi ≤ d.u_lo_ptr + 8 * ((i * d.k + j) * d.L_lo) := by
    rcases hok.hdisj_lh with h | h <;> [left; right] <;> omega
  obtain ⟨r1, rr1, hpr1, hnt_r1, hmem_r1, hval_r1⟩ :=
    biRoundShiftWords_spec (ret := base + 33) hsl_rs hlo_buf hhi_buf hdisj_e hLlo_p hfit (by omega)
      (by rw [huhi_t18]; exact hlo_fit) (by rw [huhi_t18]; exact hhi_fit)
      (by rw [dualPrepULoStridedCode_length] at hbase; omega) hp18
      (by rw [hx1_18, show base + 15 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 = base + 33 by omega])
      hx10_18 hx11_18 hx12_18 hx13_18
  obtain ⟨e1, re1, hpe1, hme1, hx20_e1, hre1⟩ :=
    step_addi_nat_ex (regions := regions) (fetch_of_slice hsl_m (k := 33) (by decide) hpr1) hpr1 (by decide)
      ((hnt_r1 .x20 (by decide)).trans ((hcs18 .x20 (Or.inr (by decide)) (by decide)).trans hs4)) (by decide)
  obtain ⟨e2, re2, hpe2, hme2, hre2⟩ :=
    step_j_ex (regions := regions) (fetch_of_slice hsl_m (k := 34) (by decide) hpe1) hpe1
      (smp_pcAt_jl base (by omega) (by decide) (by decide))
  have r1_18 := (((((((((((((((((rt1.thenDo rt2).thenDo rt3).thenDo rt4).thenDo rt5).thenDo rt6).thenDo rt7).thenDo rt8).thenDo rt9).thenDo rt10).thenDo rt11).thenDo rt12).thenDo rt13).thenDo rt14).thenDo rt15).thenDo rt16).thenDo rt17).thenDo rt18)
  have hrun := ((GuardedRunsLe.of_exact r1_18).thenDo rr1).thenDo (GuardedRunsLe.of_exact (re1.thenDo re2))
  have hcs_e2 : ∀ r, IsFullCalleeSaved r → r ≠ .x1 → r ≠ .x20 → e2.getReg r = st.getReg r := fun r hr h1 h20 =>
    (hre2 r).trans ((hre1 r h20).trans ((hnt_r1 r (isNotTemp_of_isFullCalleeSaved hr)).trans (hcs18 r hr h1)))
  refine ⟨e2, hrun.mono (by omega) (by omega), hpe2,
    ((MemOnlyIn.of_mem_eq hm18 _ _).trans hmem_r1).trans (MemOnlyIn.of_mem_eq (hme2.trans hme1) _ _),
    fun r hr => (hcs_e2 r hr.1 hr.2.1 hr.2.2.2.2.2.2.1).trans (hcs_save r hr),
    (hcs_e2 .x8 (Or.inr (by decide)) (by decide) (by decide)).trans hs0,
    (hcs_e2 .x9 (Or.inr (by decide)) (by decide) (by decide)).trans hs1,
    (hcs_e2 .x18 (Or.inr (by decide)) (by decide) (by decide)).trans hs2,
    (hcs_e2 .x19 (Or.inr (by decide)) (by decide) (by decide)).trans hs3,
    (hre2 .x20).trans hx20_e1,
    (hcs_e2 .x21 (Or.inr (by decide)) (by decide) (by decide)).trans hs5, ?_⟩
  rw [huhi_t18] at hval_r1
  exact (getS_congr_ptr fun _ _ => by unfold rdW MachineState.getMem; rw [hme2, hme1]).trans hval_r1

private theorem prepULoStrided_row_step {regions : MemoryRegions} {image : Image}
    {base i : Nat} {d : PrepULoStridedDesc} {s0 p13 st : State}
    (hslice : SliceAt image base dualPrepULoStridedCode)
    (hok : d.Ok regions image) (hdesc : d.Matches s0)
    (hbase : 0x1000 + 4 * (base + dualPrepULoStridedCode.length) < 2 ^ 64)
    (hi : i < d.k)
    (hfit : ∀ j < d.k, i < j →
      -(2 ^ (64 * d.L_lo - 1) : Int) ≤ roundShiftWords (getS s0 (d.u_hi_ptr + 8 * ((i * d.row_stride_hi + j) * d.L_hi)) d.L_hi) d.sh ∧
      roundShiftWords (getS s0 (d.u_hi_ptr + 8 * ((i * d.row_stride_hi + j) * d.L_hi)) d.L_hi) d.sh < (2 ^ (64 * d.L_lo - 1) : Int))
    (hpc_i : st.pc = pcAt (base + 13)) (hme_i : MemExcept s0 st d.ModRange)
    (hsv_i : ∀ m < 7, rdW st (d.save_ptr + 8 * m) = rdW p13 (d.save_ptr + 8 * m))
    (hcs_i : ∀ r, PrepStridedSaved r → st.getReg r = s0.getReg r)
    (hs0_i : st.getReg .x8 = BitVec.ofNat 64 d.desc_ptr) (hs1_i : st.getReg .x9 = BitVec.ofNat 64 d.save_ptr)
    (hs2_i : st.getReg .x18 = BitVec.ofNat 64 d.k) (hs3_i : st.getReg .x19 = BitVec.ofNat 64 i)
    (hs5_i : st.getReg .x21 = BitVec.ofNat 64 d.L_lo)
    (hok_i : ∀ r < i, ∀ c < d.k, r < c →
      getS st (d.u_lo_ptr + 8 * ((r * d.k + c) * d.L_lo)) d.L_lo =
      roundShiftWords (getS s0 (d.u_hi_ptr + 8 * ((r * d.row_stride_hi + c) * d.L_hi)) d.L_hi) d.sh) :
    ∃ st', GuardedRunsLe regions image st st' (5 + d.k * (36 + 10 * d.L_lo)) (5 + d.k * (36 + 10 * d.L_lo)) ∧
      MemExcept st st' d.ModRange ∧ st'.pc = pcAt (base + 13) ∧ MemExcept s0 st' d.ModRange ∧
      (∀ m < 7, rdW st' (d.save_ptr + 8 * m) = rdW p13 (d.save_ptr + 8 * m)) ∧
      (∀ r, PrepStridedSaved r → st'.getReg r = s0.getReg r) ∧
      st'.getReg .x8 = BitVec.ofNat 64 d.desc_ptr ∧ st'.getReg .x9 = BitVec.ofNat 64 d.save_ptr ∧
      st'.getReg .x18 = BitVec.ofNat 64 d.k ∧ st'.getReg .x19 = BitVec.ofNat 64 (i + 1) ∧
      st'.getReg .x21 = BitVec.ofNat 64 d.L_lo ∧
      (∀ r < i + 1, ∀ c < d.k, r < c →
        getS st' (d.u_lo_ptr + 8 * ((r * d.k + c) * d.L_lo)) d.L_lo =
        roundShiftWords (getS s0 (d.u_hi_ptr + 8 * ((r * d.row_stride_hi + c) * d.L_hi)) d.L_hi) d.sh) := by
  have hsl_m : SliceAt image base dualPrepULoStridedMainCode := hslice.left
  have hk_b : d.k ≤ 2 ^ 16 := hok.hk_ge.trans hok.hstride_b
  have hlt_ik : (st.getReg .x19).toNat < (st.getReg .x18).toNat := by
    rw [hs3_i, hs2_i, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]; exact hi
  obtain ⟨b1, rb1, hpb1, hmb1, hrb1⟩ := step_bgeu_nt_ex (regions := regions) (fetch_of_slice hsl_m (k := 13) (by decide) hpc_i) hpc_i hlt_ik
  obtain ⟨b2, rb2, hpb2, hmb2, hx20_b2, hrb2⟩ := step_addi_nat_ex (regions := regions) (fetch_of_slice hsl_m (k := 14) (by decide) hpb1) hpb1 (by decide) ((hrb1 .x19).trans hs3_i) (by decide)
  let JInv : Nat → State → Prop := fun step u =>
    u.pc = pcAt (base + 15) ∧ MemExcept s0 u d.ModRange ∧
    (∀ m < 7, rdW u (d.save_ptr + 8 * m) = rdW p13 (d.save_ptr + 8 * m)) ∧
    (∀ r, PrepStridedSaved r → u.getReg r = s0.getReg r) ∧
    u.getReg .x8 = BitVec.ofNat 64 d.desc_ptr ∧ u.getReg .x9 = BitVec.ofNat 64 d.save_ptr ∧
    u.getReg .x18 = BitVec.ofNat 64 d.k ∧ u.getReg .x19 = BitVec.ofNat 64 i ∧
    u.getReg .x20 = BitVec.ofNat 64 (i + 1 + step) ∧ u.getReg .x21 = BitVec.ofNat 64 d.L_lo ∧
    (∀ r < i, ∀ c < d.k, r < c → getS u (d.u_lo_ptr + 8 * ((r * d.k + c) * d.L_lo)) d.L_lo = roundShiftWords (getS s0 (d.u_hi_ptr + 8 * ((r * d.row_stride_hi + c) * d.L_hi)) d.L_hi) d.sh) ∧
    (∀ c, i < c → c < i + 1 + step → getS u (d.u_lo_ptr + 8 * ((i * d.k + c) * d.L_lo)) d.L_lo = roundShiftWords (getS s0 (d.u_hi_ptr + 8 * ((i * d.row_stride_hi + c) * d.L_hi)) d.L_hi) d.sh)
  have hj0 : JInv 0 b2 := ⟨hpb2, hme_i.trans (MemExcept.of_mem_eq (hmb2.trans hmb1) _),
    fun m hm => (by unfold rdW MachineState.getMem; rw [hmb2, hmb1] : rdW b2 _ = rdW st _).trans (hsv_i m hm),
    fun r hr => (hrb2 r hr.2.2.2.2.2.2.1).trans ((hrb1 r).trans (hcs_i r hr)),
    (hrb2 .x8 (by decide)).trans ((hrb1 .x8).trans hs0_i), (hrb2 .x9 (by decide)).trans ((hrb1 .x9).trans hs1_i),
    (hrb2 .x18 (by decide)).trans ((hrb1 .x18).trans hs2_i), (hrb2 .x19 (by decide)).trans ((hrb1 .x19).trans hs3_i),
    by rw [hx20_b2, Nat.add_zero], (hrb2 .x21 (by decide)).trans ((hrb1 .x21).trans hs5_i),
    fun r hr c hc hrc => (getS_congr_ptr fun _ _ => by unfold rdW MachineState.getMem; rw [hmb2, hmb1]).trans (hok_i r hr c hc hrc),
    fun _ h1 h2 => absurd h2 (by omega)⟩
  have hjstep : ∀ step u, step < d.k - (i + 1) → JInv step u →
      ∃ u', GuardedRunsLe regions image u u' (36 + 10 * d.L_lo) (36 + 10 * d.L_lo) ∧ MemExcept u u' d.ModRange ∧ JInv (step + 1) u' := by
    intro step u hstep ⟨hpc_u, hme_u, hsv_u, hcs_u, h8, h9, h18, h19, h20, h21, hprev, hcur⟩
    have hjlt : i + 1 + step < d.k := by omega
    have hfit_e := hfit (i + 1 + step) hjlt (by omega)
    obtain ⟨u', ru', hpc', hmem', hcs', h8', h9', h18', h19', h20', h21', hval'⟩ :=
      prepULoStrided_inner_step hslice hok hdesc hbase hi (by omega) hjlt hfit_e.1 hfit_e.2 hpc_u hme_u hcs_u h8 h9 h18 h19 h20 h21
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
  obtain ⟨e1, re1, hpe1, hme1, hre1⟩ := step_bgeu_taken_ex (regions := regions) (fetch_of_slice hsl_m (k := 15) (by decide) hpc3) hpc3 hge_j (smp_pcAt_br base (by omega) (by decide) (by decide))
  obtain ⟨e2, re2, hpe2, hme2, hx19_e2, hre2⟩ := step_addi_nat_ex (regions := regions) (fetch_of_slice hsl_m (k := 35) (by decide) hpe1) hpe1 (by decide) ((hre1 .x19).trans h19_3) (by decide)
  obtain ⟨e3, re3, hpe3, hme3, hre3⟩ := step_j_ex (regions := regions) (fetch_of_slice hsl_m (k := 36) (by decide) hpe2) hpe2 (smp_pcAt_jl base (by omega) (by decide) (by decide))
  have hcyc_le : (d.k - (i + 1)) * (36 + 10 * d.L_lo) ≤ d.k * (36 + 10 * d.L_lo) := Nat.mul_le_mul_right _ (by omega)
  have hrun := ((GuardedRunsLe.of_exact (rb1.thenDo rb2)).thenDo rjloop).thenDo (GuardedRunsLe.of_exact ((re1.thenDo re2).thenDo re3))
  have hm_e : e3.mem = u3.mem := hme3.trans (hme2.trans hme1)
  refine ⟨e3, hrun.mono (by omega) (by omega), ((MemExcept.of_mem_eq (hmb2.trans hmb1) _).trans hmj).trans (MemExcept.of_mem_eq hm_e _),
    hpe3, hme_u3.trans (MemExcept.of_mem_eq hm_e _),
    fun m hm => (by unfold rdW MachineState.getMem; rw [hm_e] : rdW e3 _ = rdW u3 _).trans (hsv3 m hm),
    fun r hr => (hre3 r).trans ((hre2 r hr.2.2.2.2.2.1).trans ((hre1 r).trans (hcs3 r hr))),
    (hre3 .x8).trans ((hre2 .x8 (by decide)).trans ((hre1 .x8).trans h8_3)),
    (hre3 .x9).trans ((hre2 .x9 (by decide)).trans ((hre1 .x9).trans h9_3)),
    (hre3 .x18).trans ((hre2 .x18 (by decide)).trans ((hre1 .x18).trans h18_3)),
    (hre3 .x19).trans hx19_e2, (hre3 .x21).trans ((hre2 .x21 (by decide)).trans ((hre1 .x21).trans h21_3)), ?_⟩
  intro r hr c hc hrc
  rw [getS_congr_ptr (s1 := e3) (s2 := u3) (fun _ _ => by unfold rdW MachineState.getMem; rw [hm_e])]
  by_cases hri : r = i
  · subst hri; exact hcur3 c hrc (by omega)
  · exact hprev3 r (by omega) c hc hrc

/-- **Master Relocatable Spec for `dualPrepULoStridedCode` (66 instrs):**
Rounds every strictly upper entry of strided `U_hi[i, j]` (`row_stride_hi ≥ k`, **0 copy RAM**)
right by `d.sh` 64-bit words into dense `U_lo[i, j]` (`d.L_lo` limbs), preserving ALL
`IsFullCalleeSaved` (`sp + ra, s0..s11`), touching ONLY `d.ModRange`, and returning to ANY
4-byte-aligned `retPC : BitVec 64`. -/
theorem dualPrepULoStrided_spec {regions : MemoryRegions} {image : Image}
    {base : Nat} {d : PrepULoStridedDesc} {s0 : State} {retPC : BitVec 64}
    (hslice : SliceAt image base dualPrepULoStridedCode)
    (hok : d.Ok regions image) (hdesc : d.Matches s0)
    (hbase : 0x1000 + 4 * (base + dualPrepULoStridedCode.length) < 2 ^ 64)
    (halign : retPC.toNat % 4 = 0)
    (hpc : s0.pc = pcAt base) (hra : s0.getReg .x1 = retPC)
    (hx10 : s0.getReg .x10 = BitVec.ofNat 64 d.desc_ptr)
    (hfit : ∀ i < d.k, ∀ j < d.k, i < j →
      -(2 ^ (64 * d.L_lo - 1) : Int) ≤ roundShiftWords (getS s0 (d.u_hi_ptr + 8 * ((i * d.row_stride_hi + j) * d.L_hi)) d.L_hi) d.sh ∧
      roundShiftWords (getS s0 (d.u_hi_ptr + 8 * ((i * d.row_stride_hi + j) * d.L_hi)) d.L_hi) d.sh < (2 ^ (64 * d.L_lo - 1) : Int)) :
    ∃ sf : State, GuardedRunsLe regions image s0 sf (prepULoStridedCyc d.k d.L_lo) (prepULoStridedCyc d.k d.L_lo) ∧
      sf.pc = retPC ∧
      (∀ r, IsFullCalleeSaved r → sf.getReg r = s0.getReg r) ∧
      MemExcept s0 sf d.ModRange ∧
      (∀ i < d.k, ∀ j < d.k, i < j →
        getS sf (d.u_lo_ptr + 8 * ((i * d.k + j) * d.L_lo)) d.L_lo =
        roundShiftWords (getS s0 (d.u_hi_ptr + 8 * ((i * d.row_stride_hi + j) * d.L_hi)) d.L_hi) d.sh) := by
  have hsl_m : SliceAt image base dualPrepULoStridedMainCode := hslice.left
  have hk_b : d.k ≤ 2 ^ 16 := hok.hk_ge.trans hok.hstride_b
  have hpc0 : s0.pc = pcAt (base + 0) := hpc
  have had48 : s0.getReg .x10 + signExtend12 (BitVec.ofNat 12 48) = BitVec.ofNat 64 (d.desc_ptr + 8 * 6) := by
    rw [hx10, show signExtend12 (BitVec.ofNat 12 48) = BitVec.ofNat 64 48 by decide, bv64_add]
  obtain ⟨p1, rp1, hp1, hm1, hx5_1, hr1⟩ := step_ld_buf_ex (regions := regions) (fetch_of_slice hsl_m (k := 0) (by decide) hpc0) hpc0 hok.hdesc (by decide) had48 (by decide)
  have hx5_sv : p1.getReg .x5 = BitVec.ofNat 64 d.save_ptr := hx5_1.trans hdesc.hsave_ptr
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
  have hm_10_13 : p13.mem = p10.mem := hm13.trans (hm12.trans hm11)
  have hmem_p13 : MemExcept s0 p13 d.ModRange := hm_sv.trans (MemExcept.of_mem_eq hm_10_13 _)
  have hsv_lt : d.save_ptr + 48 < 2 ^ 64 := by have := hok.hsave.lt_pow64; omega
  have hsv_vals :
      rdW p13 (d.save_ptr + 0) = s0.getReg .x1 ∧ rdW p13 (d.save_ptr + 8) = s0.getReg .x8 ∧
      rdW p13 (d.save_ptr + 16) = s0.getReg .x9 ∧ rdW p13 (d.save_ptr + 24) = s0.getReg .x18 ∧
      rdW p13 (d.save_ptr + 32) = s0.getReg .x19 ∧ rdW p13 (d.save_ptr + 40) = s0.getReg .x20 ∧
      rdW p13 (d.save_ptr + 48) = s0.getReg .x21 := by
    have hmeq : ∀ a, rdW p13 a = rdW p8 a := fun a => by unfold rdW MachineState.getMem; rw [hm_10_13, hm10, hm9]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hmeq, hso6 _ (by omega) (by omega), hso5 _ (by omega) (by omega), hso4 _ (by omega) (by omega),
          hso3 _ (by omega) (by omega), hso2 _ (by omega) (by omega), hso1 _ (by omega) (by omega),
          show d.save_ptr + 0 = d.save_ptr + 8 * 0 by omega, hsd0, hr1 .x1 (by decide)]
    · rw [hmeq, hso6 _ (by omega) (by omega), hso5 _ (by omega) (by omega), hso4 _ (by omega) (by omega),
          hso3 _ (by omega) (by omega), hso2 _ (by omega) (by omega),
          show d.save_ptr + 8 = d.save_ptr + 8 * 1 by omega, hsd1, hr2 .x8, hr1 .x8 (by decide)]
    · rw [hmeq, hso6 _ (by omega) (by omega), hso5 _ (by omega) (by omega), hso4 _ (by omega) (by omega),
          hso3 _ (by omega) (by omega), show d.save_ptr + 16 = d.save_ptr + 8 * 2 by omega, hsd2, hr3 .x9, hr2 .x9, hr1 .x9 (by decide)]
    · rw [hmeq, hso6 _ (by omega) (by omega), hso5 _ (by omega) (by omega), hso4 _ (by omega) (by omega),
          show d.save_ptr + 24 = d.save_ptr + 8 * 3 by omega, hsd3, hr4 .x18, hr3 .x18, hr2 .x18, hr1 .x18 (by decide)]
    · rw [hmeq, hso6 _ (by omega) (by omega), hso5 _ (by omega) (by omega),
          show d.save_ptr + 32 = d.save_ptr + 8 * 4 by omega, hsd4, hr5 .x19, hr4 .x19, hr3 .x19, hr2 .x19, hr1 .x19 (by decide)]
    · rw [hmeq, hso6 _ (by omega) (by omega), show d.save_ptr + 40 = d.save_ptr + 8 * 5 by omega,
          hsd5, hr6 .x20, hr5 .x20, hr4 .x20, hr3 .x20, hr2 .x20, hr1 .x20 (by decide)]
    · rw [hmeq, show d.save_ptr + 48 = d.save_ptr + 8 * 6 by omega,
          hsd6, hr7 .x21, hr6 .x21, hr5 .x21, hr4 .x21, hr3 .x21, hr2 .x21, hr1 .x21 (by decide)]
  have hdesc_p10 : ∀ idx, idx < 8 → rdW p10 (d.desc_ptr + 8 * idx) = rdW s0 (d.desc_ptr + 8 * idx) := fun idx hidx =>
    hm_sv.rdW_eq (by have := hok.hdesc.lt_pow64; omega) (by
      rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · rcases hok.hdisj_dh with h | h <;> omega
      · rcases hok.hdisj_ds with h | h <;> omega)
  let IInv : Nat → State → Prop := fun i st =>
    st.pc = pcAt (base + 13) ∧ MemExcept s0 st d.ModRange ∧
    (∀ m < 7, rdW st (d.save_ptr + 8 * m) = rdW p13 (d.save_ptr + 8 * m)) ∧
    (∀ r, PrepStridedSaved r → st.getReg r = s0.getReg r) ∧
    st.getReg .x8 = BitVec.ofNat 64 d.desc_ptr ∧ st.getReg .x9 = BitVec.ofNat 64 d.save_ptr ∧
    st.getReg .x18 = BitVec.ofNat 64 d.k ∧ st.getReg .x19 = BitVec.ofNat 64 i ∧
    st.getReg .x21 = BitVec.ofNat 64 d.L_lo ∧
    (∀ r < i, ∀ c < d.k, r < c →
      getS st (d.u_lo_ptr + 8 * ((r * d.k + c) * d.L_lo)) d.L_lo =
      roundShiftWords (getS s0 (d.u_hi_ptr + 8 * ((r * d.row_stride_hi + c) * d.L_hi)) d.L_hi) d.sh)
  have hi0 : IInv 0 p13 := ⟨hp13, hmem_p13, fun _ _ => rfl,
    fun r hr =>
      (hr13 r hr.2.2.2.2.2.1).trans ((hr12 r hr.2.2.2.2.2.2.2).trans ((hr11 r hr.2.2.2.2.1).trans
        ((hr10 r hr.2.2.2.1).trans ((hr9 r hr.2.2.1).trans ((hr8 r).trans ((hr7 r).trans ((hr6 r).trans
          ((hr5 r).trans ((hr4 r).trans ((hr3 r).trans ((hr2 r).trans (hr1 r (prepStridedSaved_notTemp hr).1.1)))))))))))),
    (hr13 .x8 (by decide)).trans ((hr12 .x8 (by decide)).trans ((hr11 .x8 (by decide)).trans hx8_10)),
    (hr13 .x9 (by decide)).trans ((hr12 .x9 (by decide)).trans ((hr11 .x9 (by decide)).trans hx9_10')),
    by rw [hr13 .x18 (by decide), hr12 .x18 (by decide), hx18_11, hdesc_p10 0 (by decide)]; exact hdesc.hk,
    hx19_13,
    by rw [hr13 .x21 (by decide), hx21_12, show rdW p11 _ = rdW p10 _ by unfold rdW MachineState.getMem; rw [hm11], hdesc_p10 2 (by decide)]; exact hdesc.hLlo,
    fun _ hr => absurd hr (Nat.not_lt_zero _)⟩
  obtain ⟨p14, riloop, _, hp14, hme14, hsv14, hcs14, _, hs1_14, hs2_14, hs3_14, _, hok14⟩ :=
    GuardedRunsLe.loop_up (R := fun a b => MemExcept a b d.ModRange)
      (fun u => MemExcept.refl u _) (fun _ _ _ => MemExcept.trans) d.k
      (fun i st hi ⟨hpc_i, hme_i, hsv_i, hcs_i, h8, h9, h18, h19, h21, hok_i⟩ =>
        prepULoStrided_row_step hslice hok hdesc hbase hi (hfit i hi) hpc_i hme_i hsv_i hcs_i h8 h9 h18 h19 h21 hok_i) hi0
  have hge_i : (p14.getReg .x18).toNat ≤ (p14.getReg .x19).toNat := by
    rw [hs3_14, hs2_14, bv64_toNat_eq (by omega)]
  obtain ⟨q0, rq0, hpq0, hmq0, hrq0⟩ := step_bgeu_taken_ex (regions := regions) (fetch_of_slice hsl_m (k := 13) (by decide) hp14) hp14 hge_i (smp_pcAt_br base (by omega) (by decide) (by decide))
  have hrst_a : ∀ (st : State) (off : Nat), st.getReg .x9 = BitVec.ofNat 64 d.save_ptr → off < 7 →
      st.getReg .x9 + signExtend12 (BitVec.ofNat 12 (8 * off)) = BitVec.ofNat 64 (d.save_ptr + 8 * off) := fun st off h9 hoff => by
    have hse : signExtend12 (BitVec.ofNat 12 (8 * off)) = BitVec.ofNat 64 (8 * off) := by
      interval_cases off <;> decide
    rw [h9, hse, bv64_add]
  obtain ⟨q1, rq1, hpq1, hmq1, hx1_q1, hrq1⟩ := step_ld_buf_ex (regions := regions) (fetch_of_slice hsl_m (k := 37) (by decide) hpq0) hpq0 hok.hsave.toRead (by decide) (hrst_a q0 0 ((hrq0 .x9).trans hs1_14) (by decide)) (by decide)
  obtain ⟨q2, rq2, hpq2, hmq2, hx8_q2, hrq2⟩ := step_ld_buf_ex (regions := regions) (fetch_of_slice hsl_m (k := 38) (by decide) hpq1) hpq1 hok.hsave.toRead (by decide) (hrst_a q1 1 ((hrq1 .x9 (by decide)).trans ((hrq0 .x9).trans hs1_14)) (by decide)) (by decide)
  obtain ⟨q3, rq3, hpq3, hmq3, hx18_q3, hrq3⟩ := step_ld_buf_ex (regions := regions) (fetch_of_slice hsl_m (k := 39) (by decide) hpq2) hpq2 hok.hsave.toRead (by decide) (hrst_a q2 3 ((hrq2 .x9 (by decide)).trans ((hrq1 .x9 (by decide)).trans ((hrq0 .x9).trans hs1_14))) (by decide)) (by decide)
  obtain ⟨q4, rq4, hpq4, hmq4, hx19_q4, hrq4⟩ := step_ld_buf_ex (regions := regions) (fetch_of_slice hsl_m (k := 40) (by decide) hpq3) hpq3 hok.hsave.toRead (by decide) (hrst_a q3 4 ((hrq3 .x9 (by decide)).trans ((hrq2 .x9 (by decide)).trans ((hrq1 .x9 (by decide)).trans ((hrq0 .x9).trans hs1_14)))) (by decide)) (by decide)
  obtain ⟨q5, rq5, hpq5, hmq5, hx20_q5, hrq5⟩ := step_ld_buf_ex (regions := regions) (fetch_of_slice hsl_m (k := 41) (by decide) hpq4) hpq4 hok.hsave.toRead (by decide) (hrst_a q4 5 ((hrq4 .x9 (by decide)).trans ((hrq3 .x9 (by decide)).trans ((hrq2 .x9 (by decide)).trans ((hrq1 .x9 (by decide)).trans ((hrq0 .x9).trans hs1_14))))) (by decide)) (by decide)
  obtain ⟨q6, rq6, hpq6, hmq6, hx21_q6, hrq6⟩ := step_ld_buf_ex (regions := regions) (fetch_of_slice hsl_m (k := 42) (by decide) hpq5) hpq5 hok.hsave.toRead (by decide) (hrst_a q5 6 ((hrq5 .x9 (by decide)).trans ((hrq4 .x9 (by decide)).trans ((hrq3 .x9 (by decide)).trans ((hrq2 .x9 (by decide)).trans ((hrq1 .x9 (by decide)).trans ((hrq0 .x9).trans hs1_14)))))) (by decide)) (by decide)
  obtain ⟨q7, rq7, hpq7, hmq7, hx9_q7, hrq7⟩ := step_ld_buf_ex (regions := regions) (fetch_of_slice hsl_m (k := 43) (by decide) hpq6) hpq6 hok.hsave.toRead (by decide) (hrst_a q6 2 ((hrq6 .x9 (by decide)).trans ((hrq5 .x9 (by decide)).trans ((hrq4 .x9 (by decide)).trans ((hrq3 .x9 (by decide)).trans ((hrq2 .x9 (by decide)).trans ((hrq1 .x9 (by decide)).trans ((hrq0 .x9).trans hs1_14))))))) (by decide)) (by decide)
  have hm_ep : q7.mem = p14.mem := hmq7.trans (hmq6.trans (hmq5.trans (hmq4.trans (hmq3.trans (hmq2.trans (hmq1.trans hmq0))))))
  have hq7_ra : q7.getReg .x1 = retPC := by
    rw [hrq7 .x1 (by decide), hrq6 .x1 (by decide), hrq5 .x1 (by decide), hrq4 .x1 (by decide),
        hrq3 .x1 (by decide), hrq2 .x1 (by decide), hx1_q1,
        show rdW q0 (d.save_ptr + 8 * 0) = rdW p14 (d.save_ptr + 8 * 0) by unfold rdW MachineState.getMem; rw [hmq0],
        hsv14 0 (by decide), show d.save_ptr + 8 * 0 = d.save_ptr + 0 by omega, hsv_vals.1, hra]
  obtain ⟨sf, rsf, hpf, hmf, hrf⟩ :=
    step_ret_pc_ex (regions := regions) (fetch_of_slice hsl_m (k := 44) (by decide) hpq7) hpq7 hq7_ra halign
  have rpro := (((((((((((rp1.thenDo rp2).thenDo rp3).thenDo rp4).thenDo rp5).thenDo rp6).thenDo rp7).thenDo rp8).thenDo rp9).thenDo rp10).thenDo rp11).thenDo rp12).thenDo rp13
  have repi := (((((((rq0.thenDo rq1).thenDo rq2).thenDo rq3).thenDo rq4).thenDo rq5).thenDo rq6).thenDo rq7).thenDo rsf
  have hrun := ((GuardedRunsLe.of_exact rpro).thenDo riloop).thenDo (GuardedRunsLe.of_exact repi)
  refine ⟨sf, hrun.mono (by unfold prepULoStridedCyc; omega) (by unfold prepULoStridedCyc; omega),
    hpf, ?_, hme14.trans (MemExcept.of_mem_eq (hmf.trans hm_ep) _),
    fun i hi j hj hij => (getS_congr_ptr fun _ _ => by unfold rdW MachineState.getMem; rw [hmf, hm_ep]).trans (hok14 i hi j hj hij)⟩
  intro r hr
  have hrest_sv : ∀ m < 7, rdW q0 (d.save_ptr + 8 * m) = rdW p13 (d.save_ptr + 8 * m) := fun m hm =>
    (by unfold rdW MachineState.getMem; rw [hmq0] : rdW q0 _ = rdW p14 _).trans (hsv14 m hm)
  rcases hr with rfl | hcs
  · exact (hrf .x2).trans ((hrq7 .x2 (by decide)).trans ((hrq6 .x2 (by decide)).trans ((hrq5 .x2 (by decide)).trans
      ((hrq4 .x2 (by decide)).trans ((hrq3 .x2 (by decide)).trans ((hrq2 .x2 (by decide)).trans
        ((hrq1 .x2 (by decide)).trans ((hrq0 .x2).trans (hcs14 .x2 ⟨Or.inl rfl, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩)))))))))
  · rcases hcs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (hrf .x1).trans (hq7_ra.trans hra.symm)
    · rw [hrf .x8, hrq7 .x8 (by decide), hrq6 .x8 (by decide), hrq5 .x8 (by decide), hrq4 .x8 (by decide), hrq3 .x8 (by decide), hx8_q2, show rdW q1 _ = rdW q0 _ by unfold rdW MachineState.getMem; rw [hmq1], hrest_sv 1 (by decide)]; exact hsv_vals.2.1
    · rw [hrf .x9, hx9_q7, show rdW q6 _ = rdW q0 _ by unfold rdW MachineState.getMem; rw [hmq6, hmq5, hmq4, hmq3, hmq2, hmq1], hrest_sv 2 (by decide)]; exact hsv_vals.2.2.1
    · rw [hrf .x18, hrq7 .x18 (by decide), hrq6 .x18 (by decide), hrq5 .x18 (by decide), hrq4 .x18 (by decide), hx18_q3, show rdW q2 _ = rdW q0 _ by unfold rdW MachineState.getMem; rw [hmq2, hmq1], hrest_sv 3 (by decide)]; exact hsv_vals.2.2.2.1
    · rw [hrf .x19, hrq7 .x19 (by decide), hrq6 .x19 (by decide), hrq5 .x19 (by decide), hx19_q4, show rdW q3 _ = rdW q0 _ by unfold rdW MachineState.getMem; rw [hmq3, hmq2, hmq1], hrest_sv 4 (by decide)]; exact hsv_vals.2.2.2.2.1
    · rw [hrf .x20, hrq7 .x20 (by decide), hrq6 .x20 (by decide), hx20_q5, show rdW q4 _ = rdW q0 _ by unfold rdW MachineState.getMem; rw [hmq4, hmq3, hmq2, hmq1], hrest_sv 5 (by decide)]; exact hsv_vals.2.2.2.2.2.1
    · rw [hrf .x21, hrq7 .x21 (by decide), hx21_q6, show rdW q5 _ = rdW q0 _ by unfold rdW MachineState.getMem; rw [hmq5, hmq4, hmq3, hmq2, hmq1], hrest_sv 6 (by decide)]; exact hsv_vals.2.2.2.2.2.2
    · exact (hrf .x22).trans ((hrq7 .x22 (by decide)).trans ((hrq6 .x22 (by decide)).trans ((hrq5 .x22 (by decide)).trans ((hrq4 .x22 (by decide)).trans ((hrq3 .x22 (by decide)).trans ((hrq2 .x22 (by decide)).trans ((hrq1 .x22 (by decide)).trans ((hrq0 .x22).trans (hcs14 .x22 ⟨Or.inr (by decide), by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩)))))))))
    · exact (hrf .x23).trans ((hrq7 .x23 (by decide)).trans ((hrq6 .x23 (by decide)).trans ((hrq5 .x23 (by decide)).trans ((hrq4 .x23 (by decide)).trans ((hrq3 .x23 (by decide)).trans ((hrq2 .x23 (by decide)).trans ((hrq1 .x23 (by decide)).trans ((hrq0 .x23).trans (hcs14 .x23 ⟨Or.inr (by decide), by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩)))))))))
    · exact (hrf .x24).trans ((hrq7 .x24 (by decide)).trans ((hrq6 .x24 (by decide)).trans ((hrq5 .x24 (by decide)).trans ((hrq4 .x24 (by decide)).trans ((hrq3 .x24 (by decide)).trans ((hrq2 .x24 (by decide)).trans ((hrq1 .x24 (by decide)).trans ((hrq0 .x24).trans (hcs14 .x24 ⟨Or.inr (by decide), by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩)))))))))
    · exact (hrf .x25).trans ((hrq7 .x25 (by decide)).trans ((hrq6 .x25 (by decide)).trans ((hrq5 .x25 (by decide)).trans ((hrq4 .x25 (by decide)).trans ((hrq3 .x25 (by decide)).trans ((hrq2 .x25 (by decide)).trans ((hrq1 .x25 (by decide)).trans ((hrq0 .x25).trans (hcs14 .x25 ⟨Or.inr (by decide), by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩)))))))))
    · exact (hrf .x26).trans ((hrq7 .x26 (by decide)).trans ((hrq6 .x26 (by decide)).trans ((hrq5 .x26 (by decide)).trans ((hrq4 .x26 (by decide)).trans ((hrq3 .x26 (by decide)).trans ((hrq2 .x26 (by decide)).trans ((hrq1 .x26 (by decide)).trans ((hrq0 .x26).trans (hcs14 .x26 ⟨Or.inr (by decide), by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩)))))))))
    · exact (hrf .x27).trans ((hrq7 .x27 (by decide)).trans ((hrq6 .x27 (by decide)).trans ((hrq5 .x27 (by decide)).trans ((hrq4 .x27 (by decide)).trans ((hrq3 .x27 (by decide)).trans ((hrq2 .x27 (by decide)).trans ((hrq1 .x27 (by decide)).trans ((hrq0 .x27).trans (hcs14 .x27 ⟨Or.inr (by decide), by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩)))))))))

end Compressor.Adapters
