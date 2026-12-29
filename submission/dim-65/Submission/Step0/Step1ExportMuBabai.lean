import Submission.Step0.Step1ExportMu

set_option autoImplicit false
set_option maxRecDepth 2048

namespace Submission.Step0

open HermiteSVP.Riscv HermiteSVP.RiscvCandidate RiscvZkvm.Rv64 RiscvZkvm.Interpreter
open Submission.Common Submission.Klein

-- =====================================================================
-- Section 3: `fpExportMuBabaiCode` (`29` instrs, pure leaf)
-- =====================================================================

/-- Pure-leaf relocatable RV64IM exporter for positive `P = 63` `MU_BABAI` (`29` instrs).
Args: `x10 = sb`, `x11 = m` (`1 ≤ m ≤ 65`), `x1 = pcAt ret`.
Writes `MU_BABAI[j * m + r] = (MU[j, r] + 2^320) / 2^321` for `r < j` and `0` for `r ≥ j`,
touching ONLY `[sb + OFF_MU_BABAI, sb + OFF_MU_BABAI + 8 * m * m)` and preserving ALL `IsCalleeSaved`. -/
def fpExportMuBabaiCode : List Instruction :=
  [ .base (.LUI  .x12 (BitVec.ofNat 20 0x452))          -- 0:  0x452000
  , .base (.ADD  .x12 .x10 .x12)                         -- 1:  dstPtr = sb + OFF_MU_BABAI
  , .base (.LUI  .x13 (BitVec.ofNat 20 0x59))            -- 2:  0x59000
  , .base (.ADD  .x13 .x10 .x13)                         -- 3:  srcPtr = sb + OFF_MU
  , .base (.ADDI .x14 .x0  (0 : BitVec 12))              -- 4:  j = 0
  -- outer loop [5..6]
  , .base (.BGEU .x14 .x11 (relBranchOff 5 28))          -- 5:  if j >= m goto 28 (ret)
  , .base (.ADDI .x15 .x0  (0 : BitVec 12))              -- 6:  r = 0
  -- inner loop 1 [7..20]: r < j
  , .base (.BGEU .x15 .x14 (relBranchOff 7 21))          -- 7:  if r >= j goto 21
  , .base (.LD   .x5  .x13 (40 : BitVec 12))             -- 8:  w5
  , .base (.LD   .x6  .x13 (48 : BitVec 12))             -- 9:  w6
  , .base (.ADDI .x7  .x5  (1  : BitVec 12))             -- 10: t5 = w5 + 1
  , .base (.SLTU .x16 .x7  .x5)                          -- 11: c
  , .base (.ADD  .x17 .x6  .x16)                         -- 12: t6 = w6 + c
  , .base (.SRLI .x7  .x7  (1  : BitVec 6))              -- 13: t5 >>> 1
  , .base (.SLLI .x17 .x17 (63 : BitVec 6))              -- 14: t6 <<< 63
  , .base (.OR   .x7  .x7  .x17)                         -- 15: res
  , .base (.SD   .x12 .x7  (0  : BitVec 12))             -- 16: *dstPtr = res
  , .base (.ADDI .x12 .x12 (8  : BitVec 12))             -- 17: dstPtr += 8
  , .base (.ADDI .x13 .x13 (56 : BitVec 12))             -- 18: srcPtr += 56
  , .base (.ADDI .x15 .x15 (1  : BitVec 12))             -- 19: r += 1
  , .base (.JAL  .x0  (relJalOff 20 7))                  -- 20: goto 7
  -- inner loop 2 [21..25]: j ≤ r < m
  , .base (.BGEU .x15 .x11 (relBranchOff 21 26))         -- 21: if r >= m goto 26
  , .base (.SD   .x12 .x0  (0  : BitVec 12))             -- 22: *dstPtr = 0
  , .base (.ADDI .x12 .x12 (8  : BitVec 12))             -- 23: dstPtr += 8
  , .base (.ADDI .x15 .x15 (1  : BitVec 12))             -- 24: r += 1
  , .base (.JAL  .x0  (relJalOff 25 21))                 -- 25: goto 21
  -- outer next + ret [26..28]
  , .base (.ADDI .x14 .x14 (1  : BitVec 12))             -- 26: j += 1
  , .base (.JAL  .x0  (relJalOff 27 5))                  -- 27: goto 5
  , .base (.JALR .x0  .x1  (0  : BitVec 12))             -- 28: ret
  ]

theorem fpExportMuBabaiCode_length : fpExportMuBabaiCode.length = 29 := rfl
theorem fpExportMuBabaiCode_encodable : fpExportMuBabaiCode.all isEncodable = true := by decide

/-- Single iteration of `fpExportMuBabaiCode` inner loop 1 (`[7..20]`, 14 instrs). -/
private theorem muBabai_inner1_step {regions : MemoryRegions} {image : Image}
    {base sb m j r : Nat} {s : State}
    (hslice : SliceAt image base fpExportMuBabaiCode)
    (mem : Step0Mem regions image sb)
    (hm : m ≤ 65) (hrj : r < j) (hjm : j < m)
    (hMU_lo : -(2 ^ 384 : Int) ≤ getS s (muTriAddr sb j r) 7)
    (hMU_hi : getS s (muTriAddr sb j r) 7 < (2 ^ 384 : Int) - (2 ^ 320 : Int))
    (hpc : s.pc = pcAt (base + 7))
    (hx12 : s.getReg .x12 = BitVec.ofNat 64 (muBabaiAddr sb m j r))
    (hx13 : s.getReg .x13 = BitVec.ofNat 64 (muTriAddr sb j r))
    (hx14 : s.getReg .x14 = BitVec.ofNat 64 j)
    (hx15 : s.getReg .x15 = BitVec.ofNat 64 r) :
    ∃ s1 : State, GuardedRunsLe regions image s s1 14 14 ∧
      s1.pc = pcAt (base + 7) ∧
      (rdW s1 (muBabaiAddr sb m j r)).toInt = (getS s (muTriAddr sb j r) 7 + (2 : Int) ^ 320) / (2 : Int) ^ 321 ∧
      (∀ a, a < 2 ^ 64 → a ≠ muBabaiAddr sb m j r → rdW s1 a = rdW s a) ∧
      s1.getReg .x12 = BitVec.ofNat 64 (muBabaiAddr sb m j (r + 1)) ∧
      s1.getReg .x13 = BitVec.ofNat 64 (muTriAddr sb j r + 56) ∧
      s1.getReg .x14 = BitVec.ofNat 64 j ∧
      s1.getReg .x15 = BitVec.ofNat 64 (r + 1) ∧
      (∀ reg, reg ≠ .x5 → reg ≠ .x6 → reg ≠ .x7 → reg ≠ .x12 → reg ≠ .x13 → reg ≠ .x15 → reg ≠ .x16 → reg ≠ .x17 →
        s1.getReg reg = s.getReg reg) := by
  have hmu_buf := (mem.muTri_ok (i := j) (j := r) (by omega) hrj).toRead
  have hdst_buf := mem.muBabai_ok hm hjm (by omega : r < m)
  obtain ⟨t0, r0, hpc0, hm0, hr0⟩ := step_bgeu_nt_ex (regions := regions) (fetch_of_slice hslice (k := 7) (by decide) hpc) hpc
    (by rw [hx15, hx14, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]; omega)
  have ha5 : t0.getReg .x13 + signExtend12 (40 : BitVec 12) = BitVec.ofNat 64 (muTriAddr sb j r + 8 * 5) := by
    rw [hr0 .x13, hx13, show signExtend12 (40 : BitVec 12) = BitVec.ofNat 64 40 by decide, bv64_add]
  obtain ⟨t1, r1, hpc1, hm1, hx5_1, hr1⟩ := step_ld_buf_ex (regions := regions) (i := 5)
    (fetch_of_slice hslice (k := 8) (by decide) hpc0) hpc0 hmu_buf (by decide) ha5 (by decide)
  have ha6 : t1.getReg .x13 + signExtend12 (48 : BitVec 12) = BitVec.ofNat 64 (muTriAddr sb j r + 8 * 6) := by
    rw [hr1 .x13 (by decide), hr0 .x13, hx13, show signExtend12 (48 : BitVec 12) = BitVec.ofNat 64 48 by decide, bv64_add]
  obtain ⟨t2, r2, hpc2, hm2, hx6_2, hr2⟩ := step_ld_buf_ex (regions := regions) (i := 6)
    (fetch_of_slice hslice (k := 9) (by decide) hpc1) hpc1 hmu_buf (by decide) ha6 (by decide)
  obtain ⟨t3, r3, hpc3, hm3, hx7_3, hr3⟩ := step_addi_ex (regions := regions) (fetch_of_slice hslice (k := 10) (by decide) hpc2) hpc2 (by decide)
  obtain ⟨t4, r4, hpc4, hm4, hx16_4, hr4⟩ := step_sltu_ex (regions := regions) (fetch_of_slice hslice (k := 11) (by decide) hpc3) hpc3 (by decide)
  obtain ⟨t5, r5, hpc5, hm5, hx17_5, hr5⟩ := step_add_ex (regions := regions) (fetch_of_slice hslice (k := 12) (by decide) hpc4) hpc4 (by decide)
  obtain ⟨t6, r6, hpc6, hm6, hx7_6, hr6⟩ := step_srli_ex (regions := regions) (fetch_of_slice hslice (k := 13) (by decide) hpc5) hpc5 (by decide)
  obtain ⟨t7, r7, hpc7, hm7, hx17_7, hr7⟩ := step_slli_ex (regions := regions) (fetch_of_slice hslice (k := 14) (by decide) hpc6) hpc6 (by decide)
  obtain ⟨t8, r8, hpc8, hm8, hx7_8, hr8⟩ := step_or_ex (regions := regions) (fetch_of_slice hslice (k := 15) (by decide) hpc7) hpc7 (by decide)
  have h12_t8 : t8.getReg .x12 = BitVec.ofNat 64 (muBabaiAddr sb m j r) :=
    (hr8 .x12 (by decide)).trans ((hr7 .x12 (by decide)).trans ((hr6 .x12 (by decide)).trans
      ((hr5 .x12 (by decide)).trans ((hr4 .x12 (by decide)).trans ((hr3 .x12 (by decide)).trans
        ((hr2 .x12 (by decide)).trans ((hr1 .x12 (by decide)).trans ((hr0 .x12).trans hx12))))))))
  have ha_dst : t8.getReg .x12 + signExtend12 (0 : BitVec 12) = BitVec.ofNat 64 (muBabaiAddr sb m j r + 8 * 0) := by
    rw [h12_t8, sext12_zero, BitVec.add_zero, Nat.mul_zero, Nat.add_zero]
  obtain ⟨t9, r9, hpc9, hwt9, hft9, hr9⟩ := step_sd_buf_ex (regions := regions) (i := 0)
    (fetch_of_slice hslice (k := 16) (by decide) hpc8) hpc8 hdst_buf (by decide) ha_dst
  obtain ⟨t10, r10, hpc10, hm10, hx12_10, hr10⟩ := step_addi_ex (regions := regions) (fetch_of_slice hslice (k := 17) (by decide) hpc9) hpc9 (by decide)
  obtain ⟨t11, r11, hpc11, hm11, hx13_11, hr11⟩ := step_addi_ex (regions := regions) (fetch_of_slice hslice (k := 18) (by decide) hpc10) hpc10 (by decide)
  obtain ⟨t12, r12, hpc12, hm12, hx15_12, hr12⟩ := step_addi_ex (regions := regions) (fetch_of_slice hslice (k := 19) (by decide) hpc11) hpc11 (by decide)
  obtain ⟨t13, r13, hpc13, hm13, hr13⟩ := step_j_ex (regions := regions)
    (fetch_of_slice hslice (k := 20) (by decide) hpc12) hpc12 (expMu_pcAt_jl base (by omega) (by decide) (by decide))
  have hmt8 : t8.mem = s.mem := hm8.trans (hm7.trans (hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans (hm1.trans hm0)))))))
  have hmt13 : t13.mem = t9.mem := hm13.trans (hm12.trans (hm11.trans hm10))
  have hres_val : (rdW t13 (muBabaiAddr sb m j r)).toInt = (getS s (muTriAddr sb j r) 7 + (2 : Int) ^ 320) / (2 : Int) ^ 321 := by
    have hrw : rdW t13 (muBabaiAddr sb m j r) = t8.getReg .x7 := by
      have : rdW t13 (muBabaiAddr sb m j r) = rdW t9 (muBabaiAddr sb m j r + 8 * 0) := by
        unfold rdW MachineState.getMem; rw [hmt13, Nat.mul_zero, Nat.add_zero]
      rw [this, hwt9]
    have hw5 : t2.getReg .x5 = rdW s (muTriAddr sb j r + 40) := by
      rw [hr2 .x5 (by decide), hx5_1]; unfold rdW MachineState.getMem; rw [hm0]
    have hw6 : t2.getReg .x6 = rdW s (muTriAddr sb j r + 48) := by
      rw [hx6_2]; unfold rdW MachineState.getMem; rw [hm1, hm0]
    rw [hrw, hx7_8, hr7 .x7 (by decide), hx7_6, hr5 .x7 (by decide), hr4 .x7 (by decide), hx7_3,
        hx17_7, hr6 .x17 (by decide), hx17_5, hr4 .x6 (by decide), hr3 .x6 (by decide), hx16_4, hx7_3, hr3 .x5 (by decide), hw5, hw6]
    simp only [BitVec.ult_iff_toNat_lt]
    exact muBabai_leaf_exact hMU_lo hMU_hi
  have hkeep : ∀ reg, reg ≠ .x5 → reg ≠ .x6 → reg ≠ .x7 → reg ≠ .x12 → reg ≠ .x13 → reg ≠ .x15 → reg ≠ .x16 → reg ≠ .x17 →
      t13.getReg reg = s.getReg reg := fun reg h5 h6 h7 h12 h13 h15 h16 h17 =>
    (hr13 reg).trans ((hr12 reg h15).trans ((hr11 reg h13).trans ((hr10 reg h12).trans ((hr9 reg).trans
      ((hr8 reg h7).trans ((hr7 reg h17).trans ((hr6 reg h7).trans ((hr5 reg h17).trans ((hr4 reg h16).trans
        ((hr3 reg h7).trans ((hr2 reg h6).trans ((hr1 reg h5).trans (hr0 reg)))))))))))))
  have rtot := (((((((((((((r0.thenDo r1).thenDo r2).thenDo r3).thenDo r4).thenDo r5).thenDo r6).thenDo r7).thenDo r8).thenDo r9).thenDo r10).thenDo r11).thenDo r12).thenDo r13)
  refine ⟨t13, (GuardedRunsLe.of_exact rtot).mono (by omega) (by omega), hpc13, hres_val,
    fun a ha hdisj => by
      have h1 : rdW t13 a = rdW t9 a := by unfold rdW MachineState.getMem; rw [hmt13]
      have h2 : rdW t8 a = rdW s a := by unfold rdW MachineState.getMem; rw [hmt8]
      rw [h1, hft9 a ha (by omega), h2],
    ?_, ?_, (hkeep .x14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx14, ?_, hkeep⟩
  · rw [hr13 .x12, hr12 .x12 (by decide), hr11 .x12 (by decide), hx12_10, hr9 .x12, h12_t8,
        show signExtend12 (8 : BitVec 12) = BitVec.ofNat 64 8 by decide, bv64_add]
    unfold muBabaiAddr; congr 1
  · rw [hr13 .x13, hr12 .x13 (by decide), hx13_11, hr10 .x13 (by decide), hr9 .x13,
        hr8 .x13 (by decide), hr7 .x13 (by decide), hr6 .x13 (by decide), hr5 .x13 (by decide),
        hr4 .x13 (by decide), hr3 .x13 (by decide), hr2 .x13 (by decide), hr1 .x13 (by decide),
        hr0 .x13, hx13, show signExtend12 (56 : BitVec 12) = BitVec.ofNat 64 56 by decide, bv64_add]
  · rw [hr13 .x15, hx15_12, hr11 .x15 (by decide), hr10 .x15 (by decide), hr9 .x15,
        hr8 .x15 (by decide), hr7 .x15 (by decide), hr6 .x15 (by decide), hr5 .x15 (by decide),
        hr4 .x15 (by decide), hr3 .x15 (by decide), hr2 .x15 (by decide), hr1 .x15 (by decide),
        hr0 .x15, hx15, show signExtend12 (1 : BitVec 12) = BitVec.ofNat 64 1 by decide, bv64_add]

/-- **Headline Verified `MU_BABAI` Pure-Leaf Exporter Specification (`fpExportMuBabai_spec`):**
Writes exact positive `P = 63` `int64` `(MU[j, r] + 2^320) / 2^321` for `r < j < m` and `0` for `j ≤ r < m`
into row-major `sb + OFF_MU_BABAI + 8 * (j * m + r)` matching `babaiInitCode`, preserving ALL `IsCalleeSaved`
and touching ONLY `[sb + OFF_MU_BABAI, sb + OFF_MU_BABAI + 8 * m * m)`. -/
theorem fpExportMuBabai_spec {regions : MemoryRegions} {image : Image}
    {base sb m ret : Nat} {s0 : State}
    (hslice : SliceAt image base fpExportMuBabaiCode)
    (mem : Step0Mem regions image sb)
    (hm1 : 1 ≤ m) (hm65 : m ≤ 65)
    (hret : 0x1000 + 4 * ret < 2 ^ 64)
    (hMU_fit : ∀ j r, r < j → j < m →
      -(2 ^ 384 : Int) ≤ getS s0 (muTriAddr sb j r) 7 ∧
      getS s0 (muTriAddr sb j r) 7 < (2 ^ 384 : Int) - (2 ^ 320 : Int))
    (hpc : s0.pc = pcAt base) (hra : s0.getReg .x1 = pcAt ret)
    (hx10 : s0.getReg .x10 = BitVec.ofNat 64 sb)
    (hx11 : s0.getReg .x11 = BitVec.ofNat 64 m) :
    ∃ sf : State,
      GuardedRunsLe regions image s0 sf (14 * m * m + 10 * m + 10) (14 * m * m + 10 * m + 10) ∧
      sf.pc = pcAt ret ∧
      MemExcept s0 sf (fun a => InRange a (sb + OFF_MU_BABAI) (sb + OFF_MU_BABAI + 8 * (m * m))) ∧
      (∀ r, IsCalleeSaved r → sf.getReg r = s0.getReg r) ∧
      (∀ j r, j < m → r < m →
        if r < j then
          (rdW sf (muBabaiAddr sb m j r)).toInt = (getS s0 (muTriAddr sb j r) 7 + (2 : Int) ^ 320) / (2 : Int) ^ 321
        else
          rdW sf (muBabaiAddr sb m j r) = 0#64) := by
  have hsb_lt := mem.hsb_lt
  obtain ⟨p1, rp1, hpc1, hmp1, hx12_1, hrp1⟩ := step_lui_ex (regions := regions) (fetch_of_slice hslice (k := 0) (by decide) hpc) hpc (by decide)
  obtain ⟨p2, rp2, hpc2, hmp2, hx12_2, hrp2⟩ := step_add_ex (regions := regions) (fetch_of_slice hslice (k := 1) (by decide) hpc1) hpc1 (by decide)
  obtain ⟨p3, rp3, hpc3, hmp3, hx13_3, hrp3⟩ := step_lui_ex (regions := regions) (fetch_of_slice hslice (k := 2) (by decide) hpc2) hpc2 (by decide)
  obtain ⟨p4, rp4, hpc4, hmp4, hx13_4, hrp4⟩ := step_add_ex (regions := regions) (fetch_of_slice hslice (k := 3) (by decide) hpc3) hpc3 (by decide)
  obtain ⟨p5, rp5, hpc5, hmp5, hx14_5, hrp5⟩ := step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 4) (by decide) hpc4) hpc4 (by decide)
  have hmp5_s0 : p5.mem = s0.mem := hmp5.trans (hmp4.trans (hmp3.trans (hmp2.trans hmp1)))
  let RowInv : Nat → State → Prop := fun j st =>
    st.pc = pcAt (base + 5) ∧
    st.getReg .x11 = BitVec.ofNat 64 m ∧
    st.getReg .x12 = BitVec.ofNat 64 (sb + OFF_MU_BABAI + 8 * (j * m)) ∧
    st.getReg .x13 = BitVec.ofNat 64 (sb + OFF_MU + 56 * (j * (j - 1) / 2)) ∧
    st.getReg .x14 = BitVec.ofNat 64 j ∧
    (∀ r, IsCalleeSaved r → st.getReg r = s0.getReg r) ∧
    MemExcept s0 st (fun a => InRange a (sb + OFF_MU_BABAI) (sb + OFF_MU_BABAI + 8 * (m * m))) ∧
    (∀ j' r', j' < j → r' < m →
      if r' < j' then
        (rdW st (muBabaiAddr sb m j' r')).toInt = (getS s0 (muTriAddr sb j' r') 7 + (2 : Int) ^ 320) / (2 : Int) ^ 321
      else rdW st (muBabaiAddr sb m j' r') = 0#64)
  have hrows : ∀ cnt, cnt ≤ m → ∀ st, RowInv (m - cnt) st →
      ∃ sf, GuardedRunsLe regions image st sf (cnt * (14 * m + 10)) (cnt * (14 * m + 10)) ∧ RowInv m sf := by
    intro cnt
    induction cnt with
    | zero => intro _ st hst; rw [Nat.sub_zero] at hst; exact ⟨st, GuardedRunsLe.zero _ _ _ |>.mono (by omega) (by omega), hst⟩
    | succ c ihc =>
      intro hcle st ⟨hpcs, hx11s, hx12s, hx13s, hx14s, hcss, hmems, hvals⟩
      set j := m - (c + 1)
      have hjm : j < m := by omega
      obtain ⟨a1, ra1, hpca1, hma1, hra1⟩ := step_bgeu_nt_ex (regions := regions) (fetch_of_slice hslice (k := 5) (by decide) hpcs) hpcs
        (by rw [hx14s, hx11s, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]; omega)
      obtain ⟨a2, ra2, hpca2, hma2, hx15_a2, hra2⟩ := step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 6) (by decide) hpca1) hpca1 (by decide)
      -- Inner loop 1: r = 0 .. j
      let L1Inv : Nat → State → Prop := fun r st1 =>
        st1.pc = pcAt (base + 7) ∧
        st1.getReg .x11 = BitVec.ofNat 64 m ∧
        st1.getReg .x12 = BitVec.ofNat 64 (muBabaiAddr sb m j r) ∧
        st1.getReg .x13 = BitVec.ofNat 64 (sb + OFF_MU + 56 * (j * (j - 1) / 2 + r)) ∧
        st1.getReg .x14 = BitVec.ofNat 64 j ∧
        st1.getReg .x15 = BitVec.ofNat 64 r ∧
        (∀ reg, IsCalleeSaved reg → st1.getReg reg = s0.getReg reg) ∧
        MemExcept s0 st1 (fun a => InRange a (sb + OFF_MU_BABAI) (sb + OFF_MU_BABAI + 8 * (m * m))) ∧
        (∀ j' r', j' < j → r' < m →
          if r' < j' then
            (rdW st1 (muBabaiAddr sb m j' r')).toInt = (getS s0 (muTriAddr sb j' r') 7 + (2 : Int) ^ 320) / (2 : Int) ^ 321
          else rdW st1 (muBabaiAddr sb m j' r') = 0#64) ∧
        (∀ r', r' < r →
          (rdW st1 (muBabaiAddr sb m j r')).toInt = (getS s0 (muTriAddr sb j r') 7 + (2 : Int) ^ 320) / (2 : Int) ^ 321)
      have hl1 : ∀ rem, rem ≤ j → ∀ st1, L1Inv (j - rem) st1 →
          ∃ st1f, GuardedRunsLe regions image st1 st1f (14 * rem) (14 * rem) ∧ L1Inv j st1f := by
        intro rem
        induction rem with
        | zero => intro _ st1 h1; rw [Nat.sub_zero] at h1; exact ⟨st1, GuardedRunsLe.zero _ _ _ |>.mono (by omega) (by omega), h1⟩
        | succ r' ihr =>
          intro hrle st1 ⟨hp1, h11_1, h12_1, h13_1, h14_1, h15_1, hcs1, hmem1, hvo1, hvi1⟩
          set r := j - (r' + 1)
          have hrj : r < j := by omega
          have hgetS_eq : getS st1 (muTriAddr sb j r) 7 = getS s0 (muTriAddr sb j r) 7 :=
            getS_congr fun l hl =>
              hmem1.rdW_eq (by have := (mem.muTri_ok (i := j) (j := r) (by omega) hrj).lt_pow64; omega)
                (by unfold InRange muTriAddr OFF_MU OFF_MU_BABAI
                    have : j * (j - 1) ≤ 64 * 63 := Nat.mul_le_mul (by omega) (by omega); omega)
          have hfit := hMU_fit j r hrj hjm
          rw [← hgetS_eq] at hfit
          obtain ⟨st2, rstep, hpc2, hval2, hfrm2, h12_2, h13_2, h14_2, h15_2, hkeep2⟩ :=
            muBabai_inner1_step hslice mem hm65 hrj hjm hfit.1 hfit.2 hp1 h12_1 h13_1 h14_1 h15_1
          have hmem2 : MemExcept s0 st2 (fun a => InRange a (sb + OFF_MU_BABAI) (sb + OFF_MU_BABAI + 8 * (m * m))) := by
            intro a ha hn
            have hdisj : a ≠ muBabaiAddr sb m j r := by
              unfold InRange at hn; unfold muBabaiAddr
              have hlt : j * m + r < m * m := by nlinarith
              omega
            rw [hfrm2 a ha hdisj]; exact hmem1.rdW_eq ha hn
          have hidx_ne : ∀ j' r', (j' < j ∧ r' < m) ∨ (j' = j ∧ r' < r) →
              muBabaiAddr sb m j' r' ≠ muBabaiAddr sb m j r := by
            intro j' r' h; unfold muBabaiAddr
            rcases h with ⟨hj', hr'⟩ | ⟨rfl, hr'⟩
            · have : j' * m + r' < j * m + r := by nlinarith
              omega
            · omega
          have hr1_eq : r + 1 = j - r' := by omega
          obtain ⟨st1f, rrest, hinv1f⟩ := ihr (by omega) st2
            ⟨hpc2, (hkeep2 .x11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h11_1,
             by rw [h12_2, hr1_eq],
             by rw [h13_2, ← hr1_eq]; unfold muTriAddr; congr 1,
             h14_2, by rw [h15_2, hr1_eq],
             fun reg hreg => (hkeep2 reg (expMu_cs_ne hreg).1 (expMu_cs_ne hreg).2.1 (expMu_cs_ne hreg).2.2.1
               (expMu_cs_ne hreg).2.2.2.2.2.1 (expMu_cs_ne hreg).2.2.2.2.2.2.1 (expMu_cs_ne hreg).2.2.2.2.2.2.2.2.1
               (expMu_cs_ne hreg).2.2.2.2.2.2.2.2.2.1 (expMu_cs_ne hreg).2.2.2.2.2.2.2.2.2.2.1).trans (hcs1 reg hreg),
             hmem2,
             fun j' r'' hj' hr'' => by
               have hlt := (mem.muBabai_ok hm65 (by omega : j' < m) hr'').lt_pow64
               rw [hfrm2 _ (by omega) (hidx_ne j' r'' (Or.inl ⟨hj', hr''⟩))]; exact hvo1 j' r'' hj' hr'',
             fun r'' hr'' => by
               by_cases heq : r'' = r
               · subst heq; rw [hval2, hgetS_eq]
               · have hlt := (mem.muBabai_ok hm65 hjm (by omega : r'' < m)).lt_pow64
                 rw [hfrm2 _ (by omega) (hidx_ne j r'' (Or.inr ⟨rfl, by omega⟩))]; exact hvi1 r'' (by omega)⟩
          exact ⟨st1f, (rstep.thenDo rrest).mono (by omega) (by omega), hinv1f⟩
      have ha2_inv : L1Inv (j - j) a2 := by
        rw [Nat.sub_self]
        refine ⟨hpca2,
          (hra2 .x11 (by decide)).trans ((hra1 .x11).trans hx11s),
          by rw [hra2 .x12 (by decide), hra1 .x12, hx12s]; unfold muBabaiAddr; congr 1,
          by rw [hra2 .x13 (by decide), hra1 .x13, hx13s, Nat.add_zero],
          (hra2 .x14 (by decide)).trans ((hra1 .x14).trans hx14s),
          by rw [hx15_a2, sext12_zero],
          fun reg hr => (hra2 reg (expMu_cs_ne hr).2.2.2.2.2.2.2.2.1).trans ((hra1 reg).trans (hcss reg hr)),
          (hmems.trans (MemExcept.of_mem_eq hma1 _)).trans (MemExcept.of_mem_eq hma2 _),
          fun j' r' hj' hr' => by unfold rdW MachineState.getMem; rw [hma2, hma1]; exact hvals j' r' hj' hr',
          fun r' hr' => by omega⟩
      obtain ⟨sL1, rl1, hpL1, h11_L1, h12_L1, h13_L1, h14_L1, h15_L1, hcsL1, hmemL1, hvoL1, hviL1⟩ := hl1 j le_rfl a2 ha2_inv
      obtain ⟨b0, rb0, hpcb0, hmb0, hrb0⟩ := step_bgeu_taken_ex (regions := regions) (fetch_of_slice hslice (k := 7) (by decide) hpL1) hpL1
        (by rw [h15_L1, h14_L1])
        (expMu_pcAt_br base (by omega) (by decide) (by decide))
      -- Inner loop 2: r = j .. m (write 0)
      let L2Inv : Nat → State → Prop := fun r st2 =>
        st2.pc = pcAt (base + 21) ∧
        st2.getReg .x11 = BitVec.ofNat 64 m ∧
        st2.getReg .x12 = BitVec.ofNat 64 (muBabaiAddr sb m j r) ∧
        st2.getReg .x13 = BitVec.ofNat 64 (sb + OFF_MU + 56 * (j * (j - 1) / 2 + j)) ∧
        st2.getReg .x14 = BitVec.ofNat 64 j ∧
        st2.getReg .x15 = BitVec.ofNat 64 r ∧
        (∀ reg, IsCalleeSaved reg → st2.getReg reg = s0.getReg reg) ∧
        MemExcept s0 st2 (fun a => InRange a (sb + OFF_MU_BABAI) (sb + OFF_MU_BABAI + 8 * (m * m))) ∧
        (∀ j' r', j' < j → r' < m →
          if r' < j' then
            (rdW st2 (muBabaiAddr sb m j' r')).toInt = (getS s0 (muTriAddr sb j' r') 7 + (2 : Int) ^ 320) / (2 : Int) ^ 321
          else rdW st2 (muBabaiAddr sb m j' r') = 0#64) ∧
        (∀ r', r' < r →
          if r' < j then
            (rdW st2 (muBabaiAddr sb m j r')).toInt = (getS s0 (muTriAddr sb j r') 7 + (2 : Int) ^ 320) / (2 : Int) ^ 321
          else rdW st2 (muBabaiAddr sb m j r') = 0#64)
      have hl2 : ∀ rem, rem ≤ m - j → ∀ st2, L2Inv (m - rem) st2 →
          ∃ st2f, GuardedRunsLe regions image st2 st2f (5 * rem) (5 * rem) ∧ L2Inv m st2f := by
        intro rem
        induction rem with
        | zero => intro _ st2 h2; rw [Nat.sub_zero] at h2; exact ⟨st2, GuardedRunsLe.zero _ _ _ |>.mono (by omega) (by omega), h2⟩
        | succ r' ihr =>
          intro hrle st2 ⟨hp2, h11_2, h12_2, h13_2, h14_2, h15_2, hcs2, hmem2, hvo2, hvi2⟩
          set r := m - (r' + 1)
          have hrm : r < m := by omega
          have hdst_buf := mem.muBabai_ok hm65 hjm hrm
          obtain ⟨q1, rq1, hpcq1, hmq1, hrq1⟩ := step_bgeu_nt_ex (regions := regions) (fetch_of_slice hslice (k := 21) (by decide) hp2) hp2
            (by rw [h15_2, h11_2, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]; omega)
          have ha_z : q1.getReg .x12 + signExtend12 (0 : BitVec 12) = BitVec.ofNat 64 (muBabaiAddr sb m j r + 8 * 0) := by
            rw [hrq1 .x12, h12_2, sext12_zero, BitVec.add_zero, Nat.mul_zero, Nat.add_zero]
          obtain ⟨q2, rq2, hpcq2, hwq2, hfq2, hrq2⟩ := step_sd_buf_ex (regions := regions) (i := 0)
            (fetch_of_slice hslice (k := 22) (by decide) hpcq1) hpcq1 hdst_buf (by decide) ha_z
          obtain ⟨q3, rq3, hpcq3, hmq3, hx12_q3, hrq3⟩ := step_addi_ex (regions := regions) (fetch_of_slice hslice (k := 23) (by decide) hpcq2) hpcq2 (by decide)
          obtain ⟨q4, rq4, hpcq4, hmq4, hx15_q4, hrq4⟩ := step_addi_ex (regions := regions) (fetch_of_slice hslice (k := 24) (by decide) hpcq3) hpcq3 (by decide)
          obtain ⟨q5, rq5, hpcq5, hmq5, hrq5⟩ := step_j_ex (regions := regions)
            (fetch_of_slice hslice (k := 25) (by decide) hpcq4) hpcq4 (expMu_pcAt_jl base (by omega) (by decide) (by decide))
          have hmq5_q2 : q5.mem = q2.mem := hmq5.trans (hmq4.trans hmq3)
          have hr1_eq : r + 1 = m - r' := by omega
          have hmemq5 : MemExcept s0 q5 (fun a => InRange a (sb + OFF_MU_BABAI) (sb + OFF_MU_BABAI + 8 * (m * m))) := by
            intro a ha hn
            have h1 : rdW q5 a = rdW q2 a := by unfold rdW MachineState.getMem; rw [hmq5_q2]
            have h2 : rdW q1 a = rdW st2 a := by unfold rdW MachineState.getMem; rw [hmq1]
            have hlt : j * m + r < m * m := by nlinarith
            rw [h1, hfq2 a ha (by unfold InRange at hn; unfold muBabaiAddr; omega), h2]
            exact hmem2.rdW_eq ha hn
          have hidx_ne : ∀ j' r'', (j' < j ∧ r'' < m) ∨ (j' = j ∧ r'' < r) →
              muBabaiAddr sb m j' r'' + 8 ≤ muBabaiAddr sb m j r ∨ muBabaiAddr sb m j r + 8 ≤ muBabaiAddr sb m j' r'' := by
            intro j' r'' h; unfold muBabaiAddr
            rcases h with ⟨hj', hr''⟩ | ⟨rfl, hr''⟩
            · have : j' * m + r'' < j * m + r := by nlinarith
              omega
            · omega
          obtain ⟨st2f, rrest, hinv2f⟩ := ihr (by omega) q5
            ⟨hpcq5,
             (hrq5 .x11).trans ((hrq4 .x11 (by decide)).trans ((hrq3 .x11 (by decide)).trans ((hrq2 .x11).trans ((hrq1 .x11).trans h11_2)))),
             by rw [hrq5 .x12, hrq4 .x12 (by decide), hx12_q3, hrq2 .x12, hrq1 .x12, h12_2,
                    show signExtend12 (8 : BitVec 12) = BitVec.ofNat 64 8 by decide, bv64_add, ← hr1_eq]
                unfold muBabaiAddr; congr 1,
             (hrq5 .x13).trans ((hrq4 .x13 (by decide)).trans ((hrq3 .x13 (by decide)).trans ((hrq2 .x13).trans ((hrq1 .x13).trans h13_2)))),
             (hrq5 .x14).trans ((hrq4 .x14 (by decide)).trans ((hrq3 .x14 (by decide)).trans ((hrq2 .x14).trans ((hrq1 .x14).trans h14_2)))),
             by rw [hrq5 .x15, hx15_q4, hrq3 .x15 (by decide), hrq2 .x15, hrq1 .x15, h15_2,
                    show signExtend12 (1 : BitVec 12) = BitVec.ofNat 64 1 by decide, bv64_add, hr1_eq],
             fun reg hr => (hrq5 reg).trans ((hrq4 reg (expMu_cs_ne hr).2.2.2.2.2.2.2.2.1).trans
               ((hrq3 reg (expMu_cs_ne hr).2.2.2.2.2.1).trans ((hrq2 reg).trans ((hrq1 reg).trans (hcs2 reg hr))))),
             hmemq5,
             fun j' r'' hj' hr'' => by
               have hlt := (mem.muBabai_ok hm65 (by omega : j' < m) hr'').lt_pow64
               have h1 : rdW q5 (muBabaiAddr sb m j' r'') = rdW q2 (muBabaiAddr sb m j' r'') := by unfold rdW MachineState.getMem; rw [hmq5_q2]
               have h2 : rdW q1 (muBabaiAddr sb m j' r'') = rdW st2 (muBabaiAddr sb m j' r'') := by unfold rdW MachineState.getMem; rw [hmq1]
               rw [h1, hfq2 _ (by omega) (by have := hidx_ne j' r'' (Or.inl ⟨hj', hr''⟩); omega), h2]
               exact hvo2 j' r'' hj' hr'',
             fun r'' hr'' => by
               by_cases heq : r'' = r
               · subst heq; rw [if_neg (by omega)]
                 have h1 : rdW q5 (muBabaiAddr sb m j r) = rdW q2 (muBabaiAddr sb m j r + 8 * 0) := by
                   unfold rdW MachineState.getMem; rw [hmq5_q2, Nat.mul_zero, Nat.add_zero]
                 rw [h1, hwq2, getReg_x0]
               · have hlt := (mem.muBabai_ok hm65 hjm (by omega : r'' < m)).lt_pow64
                 have h1 : rdW q5 (muBabaiAddr sb m j r'') = rdW q2 (muBabaiAddr sb m j r'') := by unfold rdW MachineState.getMem; rw [hmq5_q2]
                 have h2 : rdW q1 (muBabaiAddr sb m j r'') = rdW st2 (muBabaiAddr sb m j r'') := by unfold rdW MachineState.getMem; rw [hmq1]
                 rw [h1, hfq2 _ (by omega) (by have := hidx_ne j r'' (Or.inr ⟨rfl, by omega⟩); omega), h2]
                 exact hvi2 r'' (by omega)⟩
          have rqtot := GuardedRunsLe.of_exact ((((rq1.thenDo rq2).thenDo rq3).thenDo rq4).thenDo rq5)
          exact ⟨st2f, (rqtot.thenDo rrest).mono (by omega) (by omega), hinv2f⟩
      have hb0_inv : L2Inv (m - (m - j)) b0 := by
        rw [show m - (m - j) = j by omega]
        refine ⟨hpcb0, (hrb0 .x11).trans h11_L1, (hrb0 .x12).trans h12_L1, (hrb0 .x13).trans h13_L1,
          (hrb0 .x14).trans h14_L1, (hrb0 .x15).trans h15_L1,
          fun reg hr => (hrb0 reg).trans (hcsL1 reg hr), hmemL1.trans (MemExcept.of_mem_eq hmb0 _),
          fun j' r' hj' hr' => by unfold rdW MachineState.getMem; rw [hmb0]; exact hvoL1 j' r' hj' hr',
          fun r' hr' => by rw [if_pos hr']; unfold rdW MachineState.getMem; rw [hmb0]; exact hviL1 r' hr'⟩
      obtain ⟨sL2, rl2, hpL2, h11_L2, h12_L2, h13_L2, h14_L2, h15_L2, hcsL2, hmemL2, hvoL2, hviL2⟩ := hl2 (m - j) le_rfl b0 hb0_inv
      obtain ⟨e1, re1, hpce1, hme1, hre1⟩ := step_bgeu_taken_ex (regions := regions) (fetch_of_slice hslice (k := 21) (by decide) hpL2) hpL2
        (by rw [h15_L2, h11_L2])
        (expMu_pcAt_br base (by omega) (by decide) (by decide))
      obtain ⟨e2, re2, hpce2, hme2, hx14_e2, hre2⟩ := step_addi_ex (regions := regions) (fetch_of_slice hslice (k := 26) (by decide) hpce1) hpce1 (by decide)
      obtain ⟨e3, re3, hpce3, hme3, hre3⟩ := step_j_ex (regions := regions)
        (fetch_of_slice hslice (k := 27) (by decide) hpce2) hpce2 (expMu_pcAt_jl base (by omega) (by decide) (by decide))
      have htri_step : j * (j - 1) / 2 + j = (j + 1) * j / 2 := by
        cases j with
        | zero => rfl
        | succ j' =>
          have h1 : (j' + 2) * (j' + 1) = (j' + 1) * j' + 2 * (j' + 1) := by ring
          rw [show j' + 1 + 1 = j' + 2 by omega, show j' + 1 - 1 = j' by omega, h1, Nat.add_mul_div_left _ _ (by decide : 0 < 2)]
      have hj1_eq : j + 1 = m - c := by omega
      have hme3_L2 : e3.mem = sL2.mem := hme3.trans (hme2.trans hme1)
      obtain ⟨sf, rrest, hinvf⟩ := ihc (by omega) e3
        ⟨hpce3, (hre3 .x11).trans ((hre2 .x11 (by decide)).trans ((hre1 .x11).trans h11_L2)),
         by rw [hre3 .x12, hre2 .x12 (by decide), hre1 .x12, h12_L2, ← hj1_eq]
            unfold muBabaiAddr; congr 1; ring,
         by rw [hre3 .x13, hre2 .x13 (by decide), hre1 .x13, h13_L2, htri_step, ← hj1_eq]; rfl,
         by rw [hre3 .x14, hx14_e2, hre1 .x14, h14_L2, show signExtend12 (1 : BitVec 12) = BitVec.ofNat 64 1 by decide, bv64_add, hj1_eq],
         fun reg hr => (hre3 reg).trans ((hre2 reg (expMu_cs_ne hr).2.2.2.2.2.2.2.1).trans ((hre1 reg).trans (hcsL2 reg hr))),
         hmemL2.trans (MemExcept.of_mem_eq hme3_L2 _),
         fun j' r' hj' hr' => by
           unfold rdW MachineState.getMem; rw [hme3_L2]
           by_cases hje : j' = j
           · subst hje; exact hviL2 r' hr'
           · exact hvoL2 j' r' (by omega) hr'⟩
      have rrow := (((GuardedRunsLe.of_exact (ra1.thenDo ra2)).thenDo rl1).thenDo (GuardedRunsLe.of_exact rb0)).thenDo
        (rl2.thenDo (GuardedRunsLe.of_exact ((re1.thenDo re2).thenDo re3)))
      have hcyc : (2 + 14 * j + 1 + (5 * (m - j) + 3)) + c * (14 * m + 10) ≤ (c + 1) * (14 * m + 10) := by
        have h1 : 14 * j + 5 * (m - j) ≤ 14 * m := by omega
        have h2 : (c + 1) * (14 * m + 10) = (14 * m + 10) + c * (14 * m + 10) := by ring
        omega
      exact ⟨sf, (rrow.thenDo rrest).mono hcyc hcyc, hinvf⟩
  have hp5_inv : RowInv (m - m) p5 := by
    rw [Nat.sub_self]
    refine ⟨hpc5,
      (hrp5 .x11 (by decide)).trans ((hrp4 .x11 (by decide)).trans ((hrp3 .x11 (by decide)).trans
        ((hrp2 .x11 (by decide)).trans ((hrp1 .x11 (by decide)).trans hx11)))),
      by rw [hrp5 .x12 (by decide), hrp4 .x12 (by decide), hrp3 .x12 (by decide), hx12_2,
             hrp1 .x10 (by decide), hx10, hx12_1, lui_val_452, bv64_add, Nat.zero_mul, Nat.mul_zero, Nat.add_zero],
      by rw [hrp5 .x13 (by decide), hx13_4, hrp3 .x10 (by decide), hrp2 .x10 (by decide), hrp1 .x10 (by decide),
             hx10, hx13_3, expMu_lui_059, bv64_add, Nat.zero_mul, Nat.zero_div, Nat.mul_zero, Nat.add_zero],
      by rw [hx14_5, sext12_zero],
      fun r hr => (hrp5 r (expMu_cs_ne hr).2.2.2.2.2.2.2.1).trans ((hrp4 r (expMu_cs_ne hr).2.2.2.2.2.2.1).trans
        ((hrp3 r (expMu_cs_ne hr).2.2.2.2.2.2.1).trans ((hrp2 r (expMu_cs_ne hr).2.2.2.2.2.1).trans
          (hrp1 r (expMu_cs_ne hr).2.2.2.2.2.1)))),
      MemExcept.of_mem_eq hmp5_s0 _, fun j' _ hj' _ => by omega⟩
  obtain ⟨sM, rloop, hpM, h11M, _, _, h14M, hcsM, hmemM, hvalM⟩ := hrows m le_rfl p5 hp5_inv
  obtain ⟨sret, rbg, hpcret, hmbg, hrbg⟩ := step_bgeu_taken_ex (regions := regions) (fetch_of_slice hslice (k := 5) (by decide) hpM) hpM
    (by rw [h14M, h11M])
    (expMu_pcAt_br base (by omega) (by decide) (by decide))
  obtain ⟨sf, rret, hpcf, hmf, hrf⟩ := step_ret_ex (regions := regions) (fetch_of_slice hslice (k := 28) (by decide) hpcret) hpcret
    ((hrbg .x1).trans ((hcsM .x1 (by decide)).trans hra)) hret
  have hprol := GuardedRunsLe.of_exact ((((rp1.thenDo rp2).thenDo rp3).thenDo rp4).thenDo rp5)
  have rtot := (hprol.thenDo rloop).thenDo (GuardedRunsLe.of_exact (rbg.thenDo rret))
  have hcyc : 5 + m * (14 * m + 10) + 2 ≤ 14 * m * m + 10 * m + 10 := by
    have : m * (14 * m + 10) = 14 * m * m + 10 * m := by ring
    omega
  exact ⟨sf, rtot.mono hcyc hcyc, hpcf,
    (hmemM.trans (MemExcept.of_mem_eq hmbg _)).trans (MemExcept.of_mem_eq hmf _),
    fun r hr => (hrf r).trans ((hrbg r).trans (hcsM r hr)),
    fun j r hjm hrm => by
      have : rdW sf (muBabaiAddr sb m j r) = rdW sM (muBabaiAddr sb m j r) := by
        unfold rdW MachineState.getMem; rw [hmf, hmbg]
      rw [this]; exact hvalM j r hjm hrm⟩

end Submission.Step0
