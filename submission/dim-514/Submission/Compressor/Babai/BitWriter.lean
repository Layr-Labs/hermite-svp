import Submission.Compressor.Babai.BitWriterCore

/-!
# Project 3: Babai Compression — Relocatable RV64IM Bit-Writer Spec (`BitWriter`)

Re-exports `BitWriterCore` (`zeroBufCode`, `writeCoord2MCode`) and completes the verified
`Shifted-3` (`Q < 3` and `Q ≥ 3`), LSB-first remainder, and master `writeCoord2M_spec` theorems.
-/

namespace Compressor.Babai

open HermiteSVP.Riscv HermiteSVP.RiscvCandidate RiscvZkvm.Rv64 RiscvZkvm.Interpreter
open Compressor.Common

-- Helper for `writeCoord_s3_small`: finish [36..37] (`ADDI x13, x13, 2; JAL 53`)
private theorem writeCoord_s3_small_finish {regions : MemoryRegions} {image : Image}
    {base ovfRel outPtr B Q : Nat} {bs : List Bool} {s st : State}
    (hslice : SliceAt image base (writeCoord2MCode ovfRel))
    (hpc36 : st.pc = pcAt (base + 36))
    (hmost : MemOnlyIn s st outPtr (outPtr + 8 * wordsPerVec B))
    (hbwst : BitsWritten st outPtr (wordsPerVec B) (bs ++ encodeShifted3 Q))
    (h13st : st.getReg .x13 = BitVec.ofNat 64 bs.length)
    (h10st : st.getReg .x10 = s.getReg .x10) (h28st : st.getReg .x28 = s.getReg .x28)
    (hpresst : ∀ r, WriteCoordPreserved r → st.getReg r = s.getReg r) :
    ∃ sf : State, GuardedRuns regions image st sf 2 2 ∧
      sf.pc = pcAt (base + 53) ∧
      MemOnlyIn s sf outPtr (outPtr + 8 * wordsPerVec B) ∧
      BitsWritten sf outPtr (wordsPerVec B) (bs ++ encodeShifted3 Q) ∧
      sf.getReg .x13 = BitVec.ofNat 64 (bs.length + 2) ∧
      sf.getReg .x10 = s.getReg .x10 ∧ sf.getReg .x28 = s.getReg .x28 ∧
      (∀ r, WriteCoordPreserved r → sf.getReg r = s.getReg r) := by
  obtain ⟨t1, rt1, hpct1, hmt1, hx13_t1, hrt1⟩ :=
    step_addi_nat_ex (regions := regions) (wcFetch hslice 36 (by decide) hpc36)
      hpc36 (by decide) h13st (by decide)
  obtain ⟨t2, rt2, hpct2, hmt2, hrt2⟩ :=
    step_j_ex (regions := regions) (wcFetch hslice 37 (by decide) hpct1)
      hpct1 (pcAt_add_signExtend21_rel (base := base) (fromIdx := 37) (toIdx := 53) (by omega) (by omega))
  have hmt : t2.mem = st.mem := hmt2.trans hmt1
  refine ⟨t2, rt1.thenDo rt2, hpct2, hmost.trans (MemOnlyIn.of_mem_eq hmt _ _),
    ⟨hbwst.1, fun i hi b hb => by
      have : rdW t2 (outPtr + 8 * i) = rdW st (outPtr + 8 * i) := by
        unfold rdW MachineState.getMem; rw [hmt]
      rw [this]; exact hbwst.2 i hi b hb⟩,
    (hrt2 .x13).trans hx13_t1, (hrt2 .x10).trans ((hrt1 .x10 (by decide)).trans h10st),
    (hrt2 .x28).trans ((hrt1 .x28 (by decide)).trans h28st),
    fun r hr => (hrt2 r).trans ((hrt1 r hr.2.2.2.2.1).trans (hpresst r hr))⟩

-- Helper for `writeCoord_s3_small`: spill/no-spill + finish [33..37] from `s12`
private theorem writeCoord_s3_small_spill {regions : MemoryRegions} {image : Image}
    {base ovfRel outPtr B Q : Nat} {bs : List Bool} {s s9 s10 s12 : State}
    (hslice : SliceAt image base (writeCoord2MCode ovfRel))
    (hbuf : BufOk regions image outPtr (wordsPerVec B) true)
    (hB_lt : B < 2 ^ 58) (hQ3 : Q < 3) (hfit : bs.length + 2 ≤ B)
    (hw : BitsWritten s outPtr (wordsPerVec B) bs)
    (hpc12 : s12.pc = pcAt (base + 33))
    (hmem9 : s9.mem = s.mem) (hmem12 : s12.mem = s10.mem)
    (hwr10_eq : rdW s10 (outPtr + 8 * (bs.length / 64)) =
        rdW s (outPtr + 8 * (bs.length / 64)) ||| (BitVec.ofNat 64 Q <<< (bs.length % 64)))
    (hoth10 : ∀ a, a < 2 ^ 64 → a ≠ outPtr + 8 * (bs.length / 64) → rdW s10 a = rdW s9 a)
    (hx5 : s.getReg .x5 = BitVec.ofNat 64 Q)
    (hx13 : s.getReg .x13 = BitVec.ofNat 64 bs.length)
    (haddr12 : s12.getReg .x6 = BitVec.ofNat 64 (outPtr + 8 * (bs.length / 64)))
    (hx30_12 : s12.getReg .x30 = BitVec.ofNat 64 (bs.length % 64))
    (hx31_val : s12.getReg .x31 = BitVec.ofNat 64 63)
    (hreg12_keep : ∀ r, r ≠ .x6 → r ≠ .x7 → r ≠ .x30 → r ≠ .x31 → s12.getReg r = s.getReg r) :
    ∃ sf : State, GuardedRunsLe regions image s12 sf 5 5 ∧
      sf.pc = pcAt (base + 53) ∧
      MemOnlyIn s sf outPtr (outPtr + 8 * wordsPerVec B) ∧
      BitsWritten sf outPtr (wordsPerVec B) (bs ++ encodeShifted3 Q) ∧
      sf.getReg .x13 = BitVec.ofNat 64 (bs.length + 2) ∧
      sf.getReg .x10 = s.getReg .x10 ∧
      sf.getReg .x28 = s.getReg .x28 ∧
      (∀ r, WriteCoordPreserved r → sf.getReg r = s.getReg r) := by
  have hbuf_lt : outPtr + 8 * wordsPerVec B ≤ 2 ^ 64 := hbuf.lt_pow64
  have henc_s3 : encodeShifted3 Q = encodeFixedLE 2 (BitVec.ofNat 64 Q).toNat := by
    unfold encodeShifted3
    simp only [hQ3, ↓reduceIte]
    rw [bv64_toNat_eq (by omega)]
  by_cases h63 : bs.length % 64 = 63
  · have heq : s12.getReg .x30 = s12.getReg .x31 := by rw [hx30_12, hx31_val, h63]
    obtain ⟨s13, r13, hpc13, hm13, hr13⟩ :=
      step_bne_nt_ex (regions := regions) (wcFetch hslice 33 (by decide) hpc12) hpc12 heq
    obtain ⟨s14, r14, hpc14, hm14, hx30_14, hr14⟩ :=
      step_srli_ex (regions := regions) (wcFetch hslice 34 (by decide) hpc13) hpc13 (by decide)
    have hw1_lt : bs.length / 64 + 1 < wordsPerVec B := by unfold wordsPerVec; omega
    have hsd1_addr : s14.getReg .x6 + signExtend12 (8 : BitVec 12) =
        BitVec.ofNat 64 (outPtr + 8 * (bs.length / 64 + 1)) := by
      rw [hr14 .x6 (by decide), hr13 .x6, haddr12,
          show signExtend12 (8 : BitVec 12) = BitVec.ofNat 64 8 by decide, bv64_add]
      congr 1
    obtain ⟨s15, r15, hpc15, hwr15, hoth15, hr15⟩ :=
      step_sd_buf_ex (regions := regions) (wcFetch hslice 35 (by decide) hpc14)
        hpc14 hbuf hw1_lt hsd1_addr
    have hmem14 : s14.mem = s10.mem := hm14.trans (hm13.trans hmem12)
    have hmo15 : MemOnlyIn s s15 outPtr (outPtr + 8 * wordsPerVec B) := by
      intro a ha hdisj
      rw [hoth15 a ha (by omega)]
      have h1 : rdW s14 a = rdW s10 a := by unfold rdW MachineState.getMem; rw [hmem14]
      have h2 : rdW s9 a = rdW s a := by unfold rdW MachineState.getMem; rw [hmem9]
      rw [h1, hoth10 a ha (by omega), h2]
    have hbw15 : BitsWritten s15 outPtr (wordsPerVec B) (bs ++ encodeShifted3 Q) := by
      rw [henc_s3]
      refine bitsWritten_write_bits hw (by decide) (by decide) (by rw [bv64_toNat_eq (by omega)]; omega)
        (by unfold wordsPerVec; omega) hbuf_lt ?_ ?_ ?_
      · rw [hoth15 _ (by omega) (by omega)]
        have : rdW s14 (outPtr + 8 * (bs.length / 64)) = rdW s10 (outPtr + 8 * (bs.length / 64)) := by
          unfold rdW MachineState.getMem; rw [hmem14]
        rw [this]; exact hwr10_eq
      · intro _
        rw [hwr15, hx30_14, hr13 .x5, hreg12_keep .x5 (by decide) (by decide) (by decide) (by decide),
            hx5, show (1#6).toNat = 1 from rfl, h63]
      · intro a ha hne0 hne1
        rw [hoth15 a ha (hne1 (by omega))]
        have h1 : rdW s14 a = rdW s10 a := by unfold rdW MachineState.getMem; rw [hmem14]
        have h2 : rdW s9 a = rdW s a := by unfold rdW MachineState.getMem; rw [hmem9]
        rw [h1, hoth10 a ha hne0, h2]
    have hpres15 : ∀ r, WriteCoordPreserved r → s15.getReg r = s.getReg r := fun r hr =>
      (hr15 r).trans ((hr14 r hr.2.2.2.2.2.2.2.1).trans ((hr13 r).trans
        (hreg12_keep r hr.2.1 hr.2.2.1 hr.2.2.2.2.2.2.2.1 hr.2.2.2.2.2.2.2.2)))
    obtain ⟨sf, rf, hpcf, hmof, hbwf, h13f, h10f, h28f, hpresf⟩ :=
      writeCoord_s3_small_finish hslice hpc15 hmo15 hbw15
        ((hr15 .x13).trans ((hr14 .x13 (by decide)).trans ((hr13 .x13).trans
          ((hreg12_keep .x13 (by decide) (by decide) (by decide) (by decide)).trans hx13))))
        ((hr15 .x10).trans ((hr14 .x10 (by decide)).trans ((hr13 .x10).trans
          (hreg12_keep .x10 (by decide) (by decide) (by decide) (by decide)))))
        ((hr15 .x28).trans ((hr14 .x28 (by decide)).trans ((hr13 .x28).trans
          (hreg12_keep .x28 (by decide) (by decide) (by decide) (by decide)))))
        hpres15
    exact ⟨sf, GuardedRunsLe.of_exact (((r13.thenDo r14).thenDo r15).thenDo rf),
      hpcf, hmof, hbwf, h13f, h10f, h28f, hpresf⟩
  · have hne : s12.getReg .x30 ≠ s12.getReg .x31 := by
      rw [hx30_12, hx31_val]; intro h
      have := congrArg BitVec.toNat h
      rw [bv64_toNat_eq (by omega), bv64_toNat_eq (by decide)] at this
      exact h63 this
    obtain ⟨s13, r13, hpc13, hm13, hr13⟩ :=
      step_bne_taken_ex (regions := regions) (wcFetch hslice 33 (by decide) hpc12)
        hpc12 hne (pcAt_add_signExtend13_rel (base := base) (fromIdx := 33) (toIdx := 36) (by omega) (by omega))
    have hmem13 : s13.mem = s10.mem := hm13.trans hmem12
    have hmo13 : MemOnlyIn s s13 outPtr (outPtr + 8 * wordsPerVec B) := by
      have hwidx_lt : bs.length / 64 < wordsPerVec B := by unfold wordsPerVec; omega
      intro a ha hdisj
      have h1 : rdW s13 a = rdW s10 a := by unfold rdW MachineState.getMem; rw [hmem13]
      have h2 : rdW s9 a = rdW s a := by unfold rdW MachineState.getMem; rw [hmem9]
      rw [h1, hoth10 a ha (by omega), h2]
    have hbw13 : BitsWritten s13 outPtr (wordsPerVec B) (bs ++ encodeShifted3 Q) := by
      rw [henc_s3]
      refine bitsWritten_write_bits hw (by decide) (by decide) (by rw [bv64_toNat_eq (by omega)]; omega)
        (by unfold wordsPerVec; omega) hbuf_lt ?_ (fun hsp => absurd (by omega : bs.length % 64 = 63) h63) ?_
      · have : rdW s13 (outPtr + 8 * (bs.length / 64)) = rdW s10 (outPtr + 8 * (bs.length / 64)) := by
          unfold rdW MachineState.getMem; rw [hmem13]
        rw [this]; exact hwr10_eq
      · intro a ha hne0 _
        have h1 : rdW s13 a = rdW s10 a := by unfold rdW MachineState.getMem; rw [hmem13]
        have h2 : rdW s9 a = rdW s a := by unfold rdW MachineState.getMem; rw [hmem9]
        rw [h1, hoth10 a ha hne0, h2]
    have hpres13 : ∀ r, WriteCoordPreserved r → s13.getReg r = s.getReg r := fun r hr =>
      (hr13 r).trans (hreg12_keep r hr.2.1 hr.2.2.1 hr.2.2.2.2.2.2.2.1 hr.2.2.2.2.2.2.2.2)
    obtain ⟨sf, rf, hpcf, hmof, hbwf, h13f, h10f, h28f, hpresf⟩ :=
      writeCoord_s3_small_finish hslice hpc13 hmo13 hbw13
        ((hr13 .x13).trans ((hreg12_keep .x13 (by decide) (by decide) (by decide) (by decide)).trans hx13))
        ((hr13 .x10).trans (hreg12_keep .x10 (by decide) (by decide) (by decide) (by decide)))
        ((hr13 .x28).trans (hreg12_keep .x28 (by decide) (by decide) (by decide) (by decide)))
        hpres13
    exact ⟨sf, (GuardedRunsLe.of_exact (r13.thenDo rf)).mono (by omega) (by omega),
      hpcf, hmof, hbwf, h13f, h10f, h28f, hpresf⟩

-- Sub-lemma 3: Block [21..37] — Mode 1 (`Shifted-3`, `Q < 3`: write 2-bit tag `Q`)
private theorem writeCoord_s3_small {regions : MemoryRegions} {image : Image}
    {base ovfRel outPtr B Q : Nat} {bs : List Bool} {s : State}
    (hslice : SliceAt image base (writeCoord2MCode ovfRel))
    (hovf : ovfRel ≤ 500)
    (hbuf : BufOk regions image outPtr (wordsPerVec B) true)
    (hB_lt : B < 2 ^ 58) (hQ3 : Q < 3)
    (hbs_le : bs.length ≤ B) (hw : BitsWritten s outPtr (wordsPerVec B) bs)
    (hpc : s.pc = pcAt (base + 21))
    (hx5 : s.getReg .x5 = BitVec.ofNat 64 Q)
    (hx12 : s.getReg .x12 = BitVec.ofNat 64 outPtr)
    (hx13 : s.getReg .x13 = BitVec.ofNat 64 bs.length)
    (hx14 : s.getReg .x14 = BitVec.ofNat 64 B) :
    (bs.length + 2 > B ∧
      ∃ sf : State, GuardedRuns regions image s sf 3 3 ∧
        sf.pc = pcAt (base + ovfRel) ∧ sf.mem = s.mem ∧
        (∀ r, WriteCoordPreserved r → sf.getReg r = s.getReg r)) ∨
    (bs.length + 2 ≤ B ∧
      ∃ sf : State, GuardedRunsLe regions image s sf 17 17 ∧
        sf.pc = pcAt (base + 53) ∧
        MemOnlyIn s sf outPtr (outPtr + 8 * wordsPerVec B) ∧
        BitsWritten sf outPtr (wordsPerVec B) (bs ++ encodeShifted3 Q) ∧
        sf.getReg .x13 = BitVec.ofNat 64 (bs.length + 2) ∧
        sf.getReg .x10 = s.getReg .x10 ∧
        sf.getReg .x28 = s.getReg .x28 ∧
        (∀ r, WriteCoordPreserved r → sf.getReg r = s.getReg r)) := by
  obtain ⟨s1, r1, hpc1, hm1, hx6_1, hr1⟩ :=
    step_sub_ex (regions := regions) (wcFetch hslice 21 (by decide) hpc) hpc (by decide)
  obtain ⟨s2, r2, hpc2, hm2, hx7_2, hr2⟩ :=
    step_li12_ex (regions := regions) (wcFetch hslice 22 (by decide) hpc1) hpc1 (by decide)
  have hx6_2 : s2.getReg .x6 = BitVec.ofNat 64 (B - bs.length) := by
    rw [hr2 .x6 (by decide), hx6_1, hx14, hx13, bv64_sub_nat hbs_le (by omega)]
  have hx7_val : s2.getReg .x7 = BitVec.ofNat 64 2 := by
    rw [hx7_2, show signExtend12 (2 : BitVec 12) = BitVec.ofNat 64 2 by decide]
  by_cases hfit : bs.length + 2 ≤ B
  · right
    have hge_cond : (s2.getReg .x7).toNat ≤ (s2.getReg .x6).toNat := by
      rw [hx7_val, hx6_2, bv64_toNat_eq (by decide), bv64_toNat_eq (by omega)]; omega
    obtain ⟨s3, r3, hpc3, hm3, hr3⟩ :=
      step_bltu_nt_ex (regions := regions) (wcFetch hslice 23 (by decide) hpc2) hpc2 hge_cond
    obtain ⟨s4, r4, hpc4, hm4, hx6_4, hr4⟩ :=
      step_srli_ex (regions := regions) (wcFetch hslice 24 (by decide) hpc3) hpc3 (by decide)
    obtain ⟨s5, r5, hpc5, hm5, hx6_5, hr5⟩ :=
      step_slli_ex (regions := regions) (wcFetch hslice 25 (by decide) hpc4) hpc4 (by decide)
    obtain ⟨s6, r6, hpc6, hm6, hx6_6, hr6⟩ :=
      step_add_ex (regions := regions) (wcFetch hslice 26 (by decide) hpc5) hpc5 (by decide)
    have h13_3 : s3.getReg .x13 = BitVec.ofNat 64 bs.length := by
      rw [hr3 .x13, hr2 .x13 (by decide), hr1 .x13 (by decide), hx13]
    have h12_5 : s5.getReg .x12 = BitVec.ofNat 64 outPtr := by
      rw [hr5 .x12 (by decide), hr4 .x12 (by decide), hr3 .x12,
          hr2 .x12 (by decide), hr1 .x12 (by decide), hx12]
    have haddr6 : s6.getReg .x6 = BitVec.ofNat 64 (outPtr + 8 * (bs.length / 64)) := by
      rw [hx6_6, h12_5, hx6_5, hx6_4, h13_3, bv64_widx_byte_addr (by omega)]
    have hwidx_lt : bs.length / 64 < wordsPerVec B := by unfold wordsPerVec; omega
    have hld_addr : s6.getReg .x6 + signExtend12 (0 : BitVec 12) =
        BitVec.ofNat 64 (outPtr + 8 * (bs.length / 64)) := by
      rw [haddr6, sext12_zero, BitVec.add_zero]
    obtain ⟨s7, r7, hpc7, hm7, hx7_7, hr7⟩ :=
      step_ld_buf_ex (regions := regions) (wcFetch hslice 27 (by decide) hpc6)
        hpc6 hbuf.toRead hwidx_lt hld_addr (by decide)
    obtain ⟨s8, r8, hpc8, hm8, hx30_8, hr8⟩ :=
      step_sll_ex (regions := regions) (wcFetch hslice 28 (by decide) hpc7) hpc7 (by decide)
    obtain ⟨s9, r9, hpc9, hm9, hx7_9, hr9⟩ :=
      step_or_ex (regions := regions) (wcFetch hslice 29 (by decide) hpc8) hpc8 (by decide)
    have haddr9 : s9.getReg .x6 + signExtend12 (0 : BitVec 12) =
        BitVec.ofNat 64 (outPtr + 8 * (bs.length / 64)) := by
      rw [hr9 .x6 (by decide), hr8 .x6 (by decide), hr7 .x6 (by decide),
          haddr6, sext12_zero, BitVec.add_zero]
    obtain ⟨s10, r10, hpc10, hwr10, hoth10, hr10⟩ :=
      step_sd_buf_ex (regions := regions) (wcFetch hslice 30 (by decide) hpc9)
        hpc9 hbuf hwidx_lt haddr9
    obtain ⟨s11, r11, hpc11, hm11, hx30_11, hr11⟩ :=
      step_andi_ex (regions := regions) (wcFetch hslice 31 (by decide) hpc10)
        hpc10 (by decide)
    obtain ⟨s12, r12, hpc12, hm12, hx31_12, hr12⟩ :=
      step_li12_ex (regions := regions) (wcFetch hslice 32 (by decide) hpc11)
        hpc11 (by decide)
    have hmem9 : s9.mem = s.mem :=
      hm9.trans (hm8.trans (hm7.trans (hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1)))))))
    have hmem12 : s12.mem = s10.mem := hm12.trans hm11
    have h13_10 : s10.getReg .x13 = BitVec.ofNat 64 bs.length := by
      rw [hr10 .x13, hr9 .x13 (by decide), hr8 .x13 (by decide), hr7 .x13 (by decide),
          hr6 .x13 (by decide), hr5 .x13 (by decide), hr4 .x13 (by decide), h13_3]
    have h5_7 : s7.getReg .x5 = BitVec.ofNat 64 Q := by
      rw [hr7 .x5 (by decide), hr6 .x5 (by decide), hr5 .x5 (by decide), hr4 .x5 (by decide),
          hr3 .x5, hr2 .x5 (by decide), hr1 .x5 (by decide), hx5]
    have h13_7 : s7.getReg .x13 = BitVec.ofNat 64 bs.length := by
      rw [hr7 .x13 (by decide), hr6 .x13 (by decide), hr5 .x13 (by decide), hr4 .x13 (by decide), h13_3]
    have hwr10_eq : rdW s10 (outPtr + 8 * (bs.length / 64)) =
        rdW s (outPtr + 8 * (bs.length / 64)) ||| (BitVec.ofNat 64 Q <<< (bs.length % 64)) := by
      rw [hwr10, hx7_9, hr8 .x7 (by decide), hx7_7, hx30_8, h5_7, h13_7, bv64_toNat_eq (by omega)]
      congr 1; unfold rdW MachineState.getMem; rw [hm6, hm5, hm4, hm3, hm2, hm1]
    have haddr12 : s12.getReg .x6 = BitVec.ofNat 64 (outPtr + 8 * (bs.length / 64)) :=
      (hr12 .x6 (by decide)).trans ((hr11 .x6 (by decide)).trans ((hr10 .x6).trans
        ((hr9 .x6 (by decide)).trans ((hr8 .x6 (by decide)).trans ((hr7 .x6 (by decide)).trans haddr6)))))
    have hx30_12 : s12.getReg .x30 = BitVec.ofNat 64 (bs.length % 64) := by
      rw [hr12 .x30 (by decide), hx30_11, h13_10, bv64_andi63 (by omega)]
    have hx31_val : s12.getReg .x31 = BitVec.ofNat 64 63 := by
      rw [hx31_12, show signExtend12 (63 : BitVec 12) = BitVec.ofNat 64 63 by decide]
    have hreg12_keep : ∀ r, r ≠ .x6 → r ≠ .x7 → r ≠ .x30 → r ≠ .x31 → s12.getReg r = s.getReg r := by
      intro r h6 h7 h30 h31
      rw [hr12 r h31, hr11 r h30, hr10 r, hr9 r h7, hr8 r h30, hr7 r h7, hr6 r h6,
          hr5 r h6, hr4 r h6, hr3 r, hr2 r h7, hr1 r h6]
    have r_pre : GuardedRuns regions image s s12 12 12 :=
      (((((((((((r1.thenDo r2).thenDo r3).thenDo r4).thenDo r5).thenDo r6).thenDo r7).thenDo r8).thenDo r9).thenDo r10).thenDo r11).thenDo r12)
    obtain ⟨sf, rf, hpcf, hmof, hbwf, h13f, h10f, h28f, hpresf⟩ :=
      writeCoord_s3_small_spill hslice hbuf hB_lt hQ3 hfit hw hpc12 hmem9 hmem12
        hwr10_eq hoth10 hx5 hx13 haddr12 hx30_12 hx31_val hreg12_keep
    exact ⟨hfit, sf, (GuardedRunsLe.of_exact r_pre).thenDo rf,
      hpcf, hmof, hbwf, h13f, h10f, h28f, hpresf⟩
  · left
    have hlt_cond : (s2.getReg .x6).toNat < (s2.getReg .x7).toNat := by
      rw [hx6_2, hx7_val, bv64_toNat_eq (by omega), bv64_toNat_eq (by decide)]; omega
    obtain ⟨s3, r3, hpc3, hm3, hr3⟩ :=
      step_bltu_taken_ex (regions := regions) (wcFetch hslice 23 (by decide) hpc2)
        hpc2 hlt_cond (pcAt_add_signExtend13_rel (base := base) (fromIdx := 23) (toIdx := ovfRel) (by omega) (by omega))
    exact ⟨by omega, s3, (r1.thenDo r2).thenDo r3, hpc3, hm3.trans (hm2.trans hm1),
      fun r ⟨_, h6, h7, _, _, _, _, _, _⟩ => (hr3 r).trans ((hr2 r h7).trans (hr1 r h6))⟩

-- Helper for `writeCoord_s3_large`: one iteration of the 1-bit loop [42..51] (10 cycles)
private theorem writeCoord_s3_large_step {regions : MemoryRegions} {image : Image}
    {base ovfRel outPtr B Q k : Nat} {bs : List Bool} {s sm : State}
    (hslice : SliceAt image base (writeCoord2MCode ovfRel))
    (hbuf : BufOk regions image outPtr (wordsPerVec B) true)
    (hB_lt : B < 2 ^ 58) (hQ3 : 3 ≤ Q) (hfit : bs.length + Q ≤ B) (hlt : k < Q - 1)
    (hpc42 : sm.pc = pcAt (base + 42))
    (hx5m : sm.getReg .x5 = BitVec.ofNat 64 (Q - 1 - k))
    (hx13m : sm.getReg .x13 = BitVec.ofNat 64 (bs.length + k))
    (hx31m : sm.getReg .x31 = 1#64)
    (hmom : MemOnlyIn s sm outPtr (outPtr + 8 * wordsPerVec B))
    (hbwm : BitsWritten sm outPtr (wordsPerVec B) (bs ++ List.replicate k true))
    (h12m : sm.getReg .x12 = BitVec.ofNat 64 outPtr)
    (h10m : sm.getReg .x10 = s.getReg .x10) (h28m : sm.getReg .x28 = s.getReg .x28)
    (hpresm : ∀ r, WriteCoordPreserved r → sm.getReg r = s.getReg r) :
    ∃ t10 : State, GuardedRuns regions image sm t10 10 10 ∧
      t10.pc = pcAt (base + if k + 1 < Q - 1 then 42 else 52) ∧
      t10.getReg .x5 = BitVec.ofNat 64 (Q - 1 - (k + 1)) ∧
      t10.getReg .x13 = BitVec.ofNat 64 (bs.length + (k + 1)) ∧
      t10.getReg .x31 = 1#64 ∧
      MemOnlyIn s t10 outPtr (outPtr + 8 * wordsPerVec B) ∧
      BitsWritten t10 outPtr (wordsPerVec B) (bs ++ List.replicate (k + 1) true) ∧
      t10.getReg .x12 = BitVec.ofNat 64 outPtr ∧
      t10.getReg .x10 = s.getReg .x10 ∧ t10.getReg .x28 = s.getReg .x28 ∧
      (∀ r, WriteCoordPreserved r → t10.getReg r = s.getReg r) := by
  have hbuf_lt : outPtr + 8 * wordsPerVec B ≤ 2 ^ 64 := hbuf.lt_pow64
  obtain ⟨t1, rt1, hpct1, hmt1, hx6_1, hrt1⟩ :=
    step_srli_ex (regions := regions) (wcFetch hslice 42 (by decide) hpc42) hpc42 (by decide)
  obtain ⟨t2, rt2, hpct2, hmt2, hx6_2, hrt2⟩ :=
    step_slli_ex (regions := regions) (wcFetch hslice 43 (by decide) hpct1) hpct1 (by decide)
  obtain ⟨t3, rt3, hpct3, hmt3, hx6_3, hrt3⟩ :=
    step_add_ex (regions := regions) (wcFetch hslice 44 (by decide) hpct2) hpct2 (by decide)
  have haddr3 : t3.getReg .x6 = BitVec.ofNat 64 (outPtr + 8 * ((bs.length + k) / 64)) := by
    rw [hx6_3, hrt2 .x12 (by decide), hrt1 .x12 (by decide), h12m,
        hx6_2, hx6_1, hx13m, bv64_widx_byte_addr (by omega)]
  have hwidx_lt : (bs.length + k) / 64 < wordsPerVec B := by unfold wordsPerVec; omega
  have hld_addr : t3.getReg .x6 + signExtend12 (0 : BitVec 12) =
      BitVec.ofNat 64 (outPtr + 8 * ((bs.length + k) / 64)) := by
    rw [haddr3, sext12_zero, BitVec.add_zero]
  obtain ⟨t4, rt4, hpct4, hmt4, hx7_4, hrt4⟩ :=
    step_ld_buf_ex (regions := regions) (wcFetch hslice 45 (by decide) hpct3)
      hpct3 hbuf.toRead hwidx_lt hld_addr (by decide)
  obtain ⟨t5, rt5, hpct5, hmt5, hx30_5, hrt5⟩ :=
    step_sll_ex (regions := regions) (wcFetch hslice 46 (by decide) hpct4) hpct4 (by decide)
  obtain ⟨t6, rt6, hpct6, hmt6, hx7_6, hrt6⟩ :=
    step_or_ex (regions := regions) (wcFetch hslice 47 (by decide) hpct5) hpct5 (by decide)
  have hsd_addr : t6.getReg .x6 + signExtend12 (0 : BitVec 12) =
      BitVec.ofNat 64 (outPtr + 8 * ((bs.length + k) / 64)) := by
    rw [hrt6 .x6 (by decide), hrt5 .x6 (by decide), hrt4 .x6 (by decide),
        haddr3, sext12_zero, BitVec.add_zero]
  obtain ⟨t7, rt7, hpct7, hwr7, hoth7, hrt7⟩ :=
    step_sd_buf_ex (regions := regions) (wcFetch hslice 48 (by decide) hpct6)
      hpct6 hbuf hwidx_lt hsd_addr
  have h13_7 : t7.getReg .x13 = BitVec.ofNat 64 (bs.length + k) := by
    rw [hrt7 .x13, hrt6 .x13 (by decide), hrt5 .x13 (by decide), hrt4 .x13 (by decide),
        hrt3 .x13 (by decide), hrt2 .x13 (by decide), hrt1 .x13 (by decide), hx13m]
  obtain ⟨t8, rt8, hpct8, hmt8, hx13_8, hrt8⟩ :=
    step_addi_nat_ex (regions := regions) (wcFetch hslice 49 (by decide) hpct7)
      hpct7 (by decide) h13_7 (by decide)
  obtain ⟨t9, rt9, hpct9, hmt9, hx5_9, hrt9⟩ :=
    step_addi_ex (regions := regions) (wcFetch hslice 50 (by decide) hpct8)
      hpct8 (by decide)
  have hmem6 : t6.mem = sm.mem := hmt6.trans (hmt5.trans (hmt4.trans (hmt3.trans (hmt2.trans hmt1))))
  have hmem9 : t9.mem = t7.mem := hmt9.trans hmt8
  have hx5_val9 : t9.getReg .x5 = BitVec.ofNat 64 (Q - 1 - (k + 1)) := by
    rw [hx5_9, hrt8 .x5 (by decide), hrt7 .x5, hrt6 .x5 (by decide), hrt5 .x5 (by decide),
        hrt4 .x5 (by decide), hrt3 .x5 (by decide), hrt2 .x5 (by decide), hrt1 .x5 (by decide),
        hx5m, bv64_sub_one (by omega) (by omega), show Q - 1 - k - 1 = Q - 1 - (k + 1) by omega]
  have hx13_val9 : t9.getReg .x13 = BitVec.ofNat 64 (bs.length + (k + 1)) := by
    rw [hrt9 .x13 (by decide), hx13_8, show bs.length + k + 1 = bs.length + (k + 1) by omega]
  have hreg9_keep : ∀ r, r ≠ .x5 → r ≠ .x6 → r ≠ .x7 → r ≠ .x13 → r ≠ .x30 →
      t9.getReg r = sm.getReg r := fun r h5 h6 h7 h13 h30 =>
    (hrt9 r h5).trans ((hrt8 r h13).trans ((hrt7 r).trans ((hrt6 r h7).trans
      ((hrt5 r h30).trans ((hrt4 r h7).trans ((hrt3 r h6).trans
        ((hrt2 r h6).trans (hrt1 r h6))))))))
  have hmo9 : MemOnlyIn s t9 outPtr (outPtr + 8 * wordsPerVec B) := by
    refine hmom.trans ?_
    intro a ha hdisj
    have h1 : rdW t9 a = rdW t7 a := by unfold rdW MachineState.getMem; rw [hmem9]
    have h2 : rdW t6 a = rdW sm a := by unfold rdW MachineState.getMem; rw [hmem6]
    rw [h1, hoth7 a ha (by omega), h2]
  have hbw9 : BitsWritten t9 outPtr (wordsPerVec B) (bs ++ List.replicate (k + 1) true) := by
    have hlen_k : (bs ++ List.replicate k true).length = bs.length + k := by
      rw [List.length_append, List.length_replicate]
    have hbw6 : BitsWritten t6 outPtr (wordsPerVec B) (bs ++ List.replicate k true) :=
      ⟨hbwm.1, fun i hi b hb => by
        have : rdW t6 (outPtr + 8 * i) = rdW sm (outPtr + 8 * i) := by
          unfold rdW MachineState.getMem; rw [hmem6]
        rw [this]; exact hbwm.2 i hi b hb⟩
    have hwr9 : rdW t9 (outPtr + 8 * ((bs ++ List.replicate k true).length / 64)) =
        rdW t6 (outPtr + 8 * ((bs ++ List.replicate k true).length / 64)) |||
          (1#64 <<< ((BitVec.ofNat 64 (bs ++ List.replicate k true).length).toNat % 64)) := by
      have h1 : rdW t9 (outPtr + 8 * ((bs ++ List.replicate k true).length / 64)) =
          rdW t7 (outPtr + 8 * ((bs.length + k) / 64)) := by
        rw [hlen_k]; unfold rdW MachineState.getMem; rw [hmem9]
      rw [h1, hwr7, hx7_6, hrt5 .x7 (by decide), hx7_4, hx30_5,
          hrt4 .x31 (by decide), hrt3 .x31 (by decide), hrt2 .x31 (by decide),
          hrt1 .x31 (by decide), hx31m,
          hrt4 .x13 (by decide), hrt3 .x13 (by decide), hrt2 .x13 (by decide),
          hrt1 .x13 (by decide), hx13m, hlen_k]
      congr 1; unfold rdW MachineState.getMem; rw [hmt6, hmt5, hmt4]
    have hoth9 : ∀ a, a < 2 ^ 64 → a ≠ outPtr + 8 * ((bs ++ List.replicate k true).length / 64) →
        rdW t9 a = rdW t6 a := by
      intro a ha hne
      have : rdW t9 a = rdW t7 a := by unfold rdW MachineState.getMem; rw [hmem9]
      rw [this]; rw [hlen_k] at hne; exact hoth7 a ha hne
    have hnext := bitsWritten_set_one hbw6 (by rw [hlen_k]; unfold wordsPerVec; omega)
      (by rw [hlen_k]; omega) hwr9 hoth9 hbuf_lt
    simpa only [List.replicate_succ', List.append_assoc] using hnext
  have r9 : GuardedRuns regions image sm t9 9 9 :=
    ((((((((rt1.thenDo rt2).thenDo rt3).thenDo rt4).thenDo rt5).thenDo rt6).thenDo rt7).thenDo rt8).thenDo rt9)
  have hbranch : ∃ t10 : State, GuardedRuns regions image t9 t10 1 1 ∧
      t10.pc = pcAt (base + if k + 1 < Q - 1 then 42 else 52) ∧ t10.mem = t9.mem ∧
      (∀ r, t10.getReg r = t9.getReg r) := by
    by_cases hmore : k + 1 < Q - 1
    · have hne' : t9.getReg .x5 ≠ t9.getReg .x0 := by
        rw [hx5_val9, getReg_x0]; intro h
        have := congrArg BitVec.toNat h
        rw [bv64_toNat_eq (by omega), show (0#64).toNat = 0 from rfl] at this; omega
      obtain ⟨t10, rt10, hpct10, hmt10, hrt10⟩ :=
        step_bne_taken_ex (regions := regions) (wcFetch hslice 51 (by decide) hpct9)
          hpct9 hne' (pcAt_add_signExtend13_rel (base := base) (fromIdx := 51) (toIdx := 42) (by omega) (by omega))
      exact ⟨t10, rt10, by simp only [hmore, ↓reduceIte]; exact hpct10, hmt10, hrt10⟩
    · have heq' : t9.getReg .x5 = t9.getReg .x0 := by
        rw [hx5_val9, getReg_x0, show Q - 1 - (k + 1) = 0 by omega]
      obtain ⟨t10, rt10, hpct10, hmt10, hrt10⟩ :=
        step_bne_nt_ex (regions := regions) (wcFetch hslice 51 (by decide) hpct9) hpct9 heq'
      exact ⟨t10, rt10, by simp only [hmore, ↓reduceIte]; exact hpct10, hmt10, hrt10⟩
  obtain ⟨t10, rt10, hpct10, hmt10, hrt10⟩ := hbranch
  exact ⟨t10, r9.thenDo rt10, hpct10, (hrt10 .x5).trans hx5_val9, (hrt10 .x13).trans hx13_val9,
    (hrt10 .x31).trans ((hreg9_keep .x31 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx31m),
    hmo9.trans (MemOnlyIn.of_mem_eq hmt10 _ _),
    ⟨hbw9.1, fun i hi b hb => by
      have : rdW t10 (outPtr + 8 * i) = rdW t9 (outPtr + 8 * i) := by
        unfold rdW MachineState.getMem; rw [hmt10]
      rw [this]; exact hbw9.2 i hi b hb⟩,
    (hrt10 .x12).trans ((hreg9_keep .x12 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h12m),
    (hrt10 .x10).trans ((hreg9_keep .x10 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h10m),
    (hrt10 .x28).trans ((hreg9_keep .x28 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h28m),
    fun r hr => (hrt10 r).trans ((hreg9_keep r hr.1 hr.2.1 hr.2.2.1 hr.2.2.2.2.1 hr.2.2.2.2.2.2.2.1).trans (hpresm r hr))⟩

-- Sub-lemma 4: Block [38..52] — Mode 1 (`Shifted-3`, `Q ≥ 3`: write `1^(Q-1) 0`, 10 cyc/one)
private theorem writeCoord_s3_large {regions : MemoryRegions} {image : Image}
    {base ovfRel outPtr B Q : Nat} {bs : List Bool} {s : State}
    (hslice : SliceAt image base (writeCoord2MCode ovfRel))
    (hovf : ovfRel ≤ 500)
    (hbuf : BufOk regions image outPtr (wordsPerVec B) true)
    (hB_lt : B < 2 ^ 58) (hQ3 : 3 ≤ Q) (hQ_lt : Q < 2 ^ 64)
    (hbs_le : bs.length ≤ B) (hw : BitsWritten s outPtr (wordsPerVec B) bs)
    (hpc : s.pc = pcAt (base + 38))
    (hx5 : s.getReg .x5 = BitVec.ofNat 64 Q)
    (hx12 : s.getReg .x12 = BitVec.ofNat 64 outPtr)
    (hx13 : s.getReg .x13 = BitVec.ofNat 64 bs.length)
    (hx14 : s.getReg .x14 = BitVec.ofNat 64 B) :
    (bs.length + Q > B ∧
      ∃ sf : State, GuardedRuns regions image s sf 2 2 ∧
        sf.pc = pcAt (base + ovfRel) ∧ sf.mem = s.mem ∧
        (∀ r, WriteCoordPreserved r → sf.getReg r = s.getReg r)) ∨
    (bs.length + Q ≤ B ∧
      ∃ sf : State, GuardedRuns regions image s sf (5 + 10 * (Q - 1)) (5 + 10 * (Q - 1)) ∧
        sf.pc = pcAt (base + 53) ∧
        MemOnlyIn s sf outPtr (outPtr + 8 * wordsPerVec B) ∧
        BitsWritten sf outPtr (wordsPerVec B) (bs ++ encodeShifted3 Q) ∧
        sf.getReg .x13 = BitVec.ofNat 64 (bs.length + Q) ∧
        sf.getReg .x10 = s.getReg .x10 ∧
        sf.getReg .x28 = s.getReg .x28 ∧
        (∀ r, WriteCoordPreserved r → sf.getReg r = s.getReg r)) := by
  obtain ⟨s1, r1, hpc1, hm1, hx6_1, hr1⟩ :=
    step_sub_ex (regions := regions) (wcFetch hslice 38 (by decide) hpc) hpc (by decide)
  have hx6_val : s1.getReg .x6 = BitVec.ofNat 64 (B - bs.length) := by
    rw [hx6_1, hx14, hx13, bv64_sub_nat hbs_le (by omega)]
  have hx5_1 : s1.getReg .x5 = BitVec.ofNat 64 Q := (hr1 .x5 (by decide)).trans hx5
  by_cases hfit : bs.length + Q ≤ B
  · right
    have hge_cond : (s1.getReg .x5).toNat ≤ (s1.getReg .x6).toNat := by
      rw [hx5_1, hx6_val, bv64_toNat_eq hQ_lt, bv64_toNat_eq (by omega)]; omega
    obtain ⟨s2, r2, hpc2, hm2, hr2⟩ :=
      step_bltu_nt_ex (regions := regions) (wcFetch hslice 39 (by decide) hpc1) hpc1 hge_cond
    obtain ⟨s3, r3, hpc3, hm3, hx5_3, hr3⟩ :=
      step_addi_ex (regions := regions) (wcFetch hslice 40 (by decide) hpc2) hpc2 (by decide)
    obtain ⟨s4, r4, hpc4, hm4, hx31_4, hr4⟩ :=
      step_li12_ex (regions := regions) (wcFetch hslice 41 (by decide) hpc3) hpc3 (by decide)
    have hx5_4 : s4.getReg .x5 = BitVec.ofNat 64 (Q - 1) := by
      rw [hr4 .x5 (by decide), hx5_3, hr2 .x5, hx5_1, bv64_sub_one (by omega) hQ_lt]
    have hx31_val : s4.getReg .x31 = 1#64 := by rw [hx31_4, sext12_one]
    have hmem4 : s4.mem = s.mem := hm4.trans (hm3.trans (hm2.trans hm1))
    have hreg4 : ∀ r, r ≠ .x5 → r ≠ .x6 → r ≠ .x31 → s4.getReg r = s.getReg r := fun r h5 h6 h31 =>
      (hr4 r h31).trans ((hr3 r h5).trans ((hr2 r).trans (hr1 r h6)))
    let Inv : Nat → State → Prop := fun k st =>
      st.pc = pcAt (base + if k < Q - 1 then 42 else 52) ∧
      st.getReg .x5 = BitVec.ofNat 64 (Q - 1 - k) ∧
      st.getReg .x13 = BitVec.ofNat 64 (bs.length + k) ∧
      st.getReg .x31 = 1#64 ∧
      MemOnlyIn s st outPtr (outPtr + 8 * wordsPerVec B) ∧
      BitsWritten st outPtr (wordsPerVec B) (bs ++ List.replicate k true) ∧
      st.getReg .x12 = BitVec.ofNat 64 outPtr ∧
      st.getReg .x10 = s.getReg .x10 ∧ st.getReg .x28 = s.getReg .x28 ∧
      (∀ r, WriteCoordPreserved r → st.getReg r = s.getReg r)
    have hloop : ∀ k, k ≤ Q - 1 →
        ∃ sm, GuardedRuns regions image s4 sm (10 * k) (10 * k) ∧ Inv k sm := by
      intro k hk
      induction k with
      | zero =>
        refine ⟨s4, GuardedRuns.zero regions image s4,
          by simp only [show 0 < Q - 1 by omega, ↓reduceIte]; exact hpc4,
          by rw [hx5_4, Nat.sub_zero],
          by rw [hreg4 .x13 (by decide) (by decide) (by decide), hx13, Nat.add_zero],
          hx31_val, MemOnlyIn.of_mem_eq hmem4 _ _,
          ⟨by simpa only [List.replicate_zero, List.append_nil] using hw.1, fun i hi b hb => by
            have : rdW s4 (outPtr + 8 * i) = rdW s (outPtr + 8 * i) := by
              unfold rdW MachineState.getMem; rw [hmem4]
            rw [this, List.replicate_zero, List.append_nil]; exact hw.2 i hi b hb⟩,
          (hreg4 .x12 (by decide) (by decide) (by decide)).trans hx12,
          hreg4 .x10 (by decide) (by decide) (by decide),
          hreg4 .x28 (by decide) (by decide) (by decide),
          fun r hr => hreg4 r hr.1 hr.2.1 hr.2.2.2.2.2.2.2.2⟩
      | succ k ih =>
        obtain ⟨sm, rm, hpcm, hx5m, hx13m, hx31m, hmom, hbwm, h12m, h10m, h28m, hpresm⟩ :=
          ih (Nat.le_of_succ_le hk)
        have hlt : k < Q - 1 := hk
        have hpc42 : sm.pc = pcAt (base + 42) := by simpa only [hlt, ↓reduceIte] using hpcm
        obtain ⟨t10, rt, hpct, hx5t, hx13t, hx31t, hmot, hbwt, h12t, h10t, h28t, hprest⟩ :=
          writeCoord_s3_large_step hslice hbuf hB_lt hQ3 hfit hlt hpc42 hx5m hx13m hx31m hmom hbwm
            h12m h10m h28m hpresm
        have hst : 10 * k + 10 = 10 * (k + 1) := by omega
        exact ⟨t10, hst ▸ rm.thenDo rt, hpct, hx5t, hx13t, hx31t, hmot, hbwt, h12t, h10t, h28t, hprest⟩
    obtain ⟨sm, rm, hpcm, _, hx13m, _, hmom, hbwm, _, h10m, h28m, hpresm⟩ := hloop (Q - 1) le_rfl
    have hpc52 : sm.pc = pcAt (base + 52) := by simpa only [Nat.lt_irrefl, ↓reduceIte] using hpcm
    obtain ⟨sf, rf, hpcf, hmf, hx13f, hrf⟩ :=
      step_addi_nat_ex (regions := regions) (wcFetch hslice 52 (by decide) hpc52)
        hpc52 (by decide) hx13m (by decide)
    have hbwf : BitsWritten sf outPtr (wordsPerVec B) (bs ++ encodeShifted3 Q) := by
      have hsame : BitsWritten sf outPtr (wordsPerVec B) (bs ++ List.replicate (Q - 1) true) :=
        ⟨hbwm.1, fun i hi b hb => by
          have : rdW sf (outPtr + 8 * i) = rdW sm (outPtr + 8 * i) := by
            unfold rdW MachineState.getMem; rw [hmf]
          rw [this]; exact hbwm.2 i hi b hb⟩
      have h0 := bitsWritten_append_zeros (k := 1) hsame
        (by rw [List.length_append, List.length_replicate]; unfold wordsPerVec; omega)
      have henc : encodeShifted3 Q = List.replicate (Q - 1) true ++ [false] := by
        unfold encodeShifted3
        have hnot3 : ¬(Q < 3) := by omega
        simp only [hnot3, ↓reduceIte, encodeUnary]
      simpa only [henc, List.replicate_one, List.append_assoc] using h0
    have htot : 4 + 10 * (Q - 1) + 1 = 5 + 10 * (Q - 1) := by omega
    have r_pre : GuardedRuns regions image s s4 4 4 := ((r1.thenDo r2).thenDo r3).thenDo r4
    exact ⟨hfit, sf, htot ▸ ((r_pre.thenDo rm).thenDo rf), hpcf,
      hmom.trans (MemOnlyIn.of_mem_eq hmf _ _), hbwf,
      by rw [hx13f, show bs.length + (Q - 1) + 1 = bs.length + Q by omega],
      (hrf .x10 (by decide)).trans h10m, (hrf .x28 (by decide)).trans h28m,
      fun r hr => (hrf r hr.2.2.2.2.1).trans (hpresm r hr)⟩
  · left
    have hlt_cond : (s1.getReg .x6).toNat < (s1.getReg .x5).toNat := by
      rw [hx6_val, hx5_1, bv64_toNat_eq (by omega), bv64_toNat_eq hQ_lt]; omega
    obtain ⟨s2, r2, hpc2, hm2, hr2⟩ :=
      step_bltu_taken_ex (regions := regions) (wcFetch hslice 39 (by decide) hpc1)
        hpc1 hlt_cond (pcAt_add_signExtend13_rel (base := base) (fromIdx := 39) (toIdx := ovfRel) (by omega) (by omega))
    exact ⟨by omega, s2, r1.thenDo r2, hpc2, hm2.trans hm1,
      fun r ⟨_, h6, _, _, _, _, _, _, _⟩ => (hr2 r).trans (hr1 r h6)⟩

-- Helper for `writeCoord_rem`: spill/no-spill + finish [66..69] from `s13`
private theorem writeCoord_rem_spill {regions : MemoryRegions} {image : Image}
    {base ovfRel outPtr B m' : Nat} {bs : List Bool} {s s9 s10 s13 : State}
    (hslice : SliceAt image base (writeCoord2MCode ovfRel))
    (hbuf : BufOk regions image outPtr (wordsPerVec B) true)
    (hB_lt : B < 2 ^ 58) (hm : m' + 1 < 64)
    (hrem_lt : (s.getReg .x10).toNat < 2 ^ (m' + 1))
    (hfit : bs.length + (m' + 1) ≤ B)
    (hw : BitsWritten s outPtr (wordsPerVec B) bs)
    (hpc13 : s13.pc = pcAt (base + 66))
    (hmem9 : s9.mem = s.mem) (hmem13 : s13.mem = s10.mem)
    (hwr10_eq : rdW s10 (outPtr + 8 * (bs.length / 64)) =
        rdW s (outPtr + 8 * (bs.length / 64)) ||| (s.getReg .x10 <<< (bs.length % 64)))
    (hoth10 : ∀ a, a < 2 ^ 64 → a ≠ outPtr + 8 * (bs.length / 64) → rdW s10 a = rdW s9 a)
    (hx13 : s.getReg .x13 = BitVec.ofNat 64 bs.length)
    (haddr13 : s13.getReg .x6 = BitVec.ofNat 64 (outPtr + 8 * (bs.length / 64)))
    (hx31_val : s13.getReg .x31 = BitVec.ofNat 64 (64 - bs.length % 64))
    (hx28_13 : s13.getReg .x28 = BitVec.ofNat 64 (m' + 1))
    (hreg13_keep : ∀ r, r ≠ .x6 → r ≠ .x7 → r ≠ .x30 → r ≠ .x31 → s13.getReg r = s.getReg r) :
    ∃ sf : State, GuardedRunsLe regions image s13 sf 4 4 ∧
      sf.pc = pcAt (base + 70) ∧
      MemOnlyIn s sf outPtr (outPtr + 8 * wordsPerVec B) ∧
      BitsWritten sf outPtr (wordsPerVec B) (bs ++ encodeFixedLE (m' + 1) (s.getReg .x10).toNat) ∧
      sf.getReg .x13 = BitVec.ofNat 64 (bs.length + (m' + 1)) ∧
      (∀ r, WriteCoordPreserved r → sf.getReg r = s.getReg r) := by
  have hbuf_lt : outPtr + 8 * wordsPerVec B ≤ 2 ^ 64 := hbuf.lt_pow64
  have hfin : ∀ (st : State), st.pc = pcAt (base + 69) →
      MemOnlyIn s st outPtr (outPtr + 8 * wordsPerVec B) →
      BitsWritten st outPtr (wordsPerVec B) (bs ++ encodeFixedLE (m' + 1) (s.getReg .x10).toNat) →
      st.getReg .x13 = BitVec.ofNat 64 bs.length →
      st.getReg .x28 = BitVec.ofNat 64 (m' + 1) →
      (∀ r, WriteCoordPreserved r → st.getReg r = s.getReg r) →
      ∃ sf : State, GuardedRuns regions image st sf 1 1 ∧
        sf.pc = pcAt (base + 70) ∧
        MemOnlyIn s sf outPtr (outPtr + 8 * wordsPerVec B) ∧
        BitsWritten sf outPtr (wordsPerVec B) (bs ++ encodeFixedLE (m' + 1) (s.getReg .x10).toNat) ∧
        sf.getReg .x13 = BitVec.ofNat 64 (bs.length + (m' + 1)) ∧
        (∀ r, WriteCoordPreserved r → sf.getReg r = s.getReg r) := by
    intro st hpc69 hmost hbwst h13st h28st hpresst
    obtain ⟨sf, rf, hpcf, hmf, hx13f, hrf⟩ :=
      step_add_ex (regions := regions) (wcFetch hslice 69 (by decide) hpc69) hpc69 (by decide)
    refine ⟨sf, rf, hpcf, hmost.trans (MemOnlyIn.of_mem_eq hmf _ _),
      ⟨hbwst.1, fun i hi b hb => by
        have : rdW sf (outPtr + 8 * i) = rdW st (outPtr + 8 * i) := by
          unfold rdW MachineState.getMem; rw [hmf]
        rw [this]; exact hbwst.2 i hi b hb⟩,
      by rw [hx13f, h13st, h28st, bv64_add],
      fun r hr => (hrf r hr.2.2.2.2.1).trans (hpresst r hr)⟩
  by_cases hspill : bs.length % 64 + (m' + 1) > 64
  · have hlt_cond : (s13.getReg .x31).toNat < (s13.getReg .x28).toNat := by
      rw [hx31_val, hx28_13, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]; omega
    obtain ⟨s14, r14, hpc14, hm14, hr14⟩ :=
      step_bgeu_nt_ex (regions := regions) (wcFetch hslice 66 (by decide) hpc13) hpc13 hlt_cond
    obtain ⟨s15, r15, hpc15, hm15, hx30_15, hr15⟩ :=
      step_srl_ex (regions := regions) (wcFetch hslice 67 (by decide) hpc14) hpc14 (by decide)
    have hw1_lt : bs.length / 64 + 1 < wordsPerVec B := by unfold wordsPerVec; omega
    have hsd1_addr : s15.getReg .x6 + signExtend12 (8 : BitVec 12) =
        BitVec.ofNat 64 (outPtr + 8 * (bs.length / 64 + 1)) := by
      rw [hr15 .x6 (by decide), hr14 .x6, haddr13,
          show signExtend12 (8 : BitVec 12) = BitVec.ofNat 64 8 by decide, bv64_add]
      congr 1
    obtain ⟨s16, r16, hpc16, hwr16, hoth16, hr16⟩ :=
      step_sd_buf_ex (regions := regions) (wcFetch hslice 68 (by decide) hpc15)
        hpc15 hbuf hw1_lt hsd1_addr
    have hmem15 : s15.mem = s10.mem := hm15.trans (hm14.trans hmem13)
    have hmo16 : MemOnlyIn s s16 outPtr (outPtr + 8 * wordsPerVec B) := by
      intro a ha hdisj
      rw [hoth16 a ha (by omega)]
      have h1 : rdW s15 a = rdW s10 a := by unfold rdW MachineState.getMem; rw [hmem15]
      have h2 : rdW s9 a = rdW s a := by unfold rdW MachineState.getMem; rw [hmem9]
      rw [h1, hoth10 a ha (by omega), h2]
    have hbw16 : BitsWritten s16 outPtr (wordsPerVec B)
        (bs ++ encodeFixedLE (m' + 1) (s.getReg .x10).toNat) := by
      refine bitsWritten_write_bits hw (by omega) hm hrem_lt
        (by unfold wordsPerVec; omega) hbuf_lt ?_ ?_ ?_
      · rw [hoth16 _ (by omega) (by omega)]
        have : rdW s15 (outPtr + 8 * (bs.length / 64)) = rdW s10 (outPtr + 8 * (bs.length / 64)) := by
          unfold rdW MachineState.getMem; rw [hmem15]
        rw [this]; exact hwr10_eq
      · intro _
        have hrem_sh : (s14.getReg .x31).toNat % 64 = 64 - bs.length % 64 := by
          rw [hr14 .x31, hx31_val, bv64_toNat_eq (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [hwr16, hx30_15, hrem_sh, hr14 .x10,
            hreg13_keep .x10 (by decide) (by decide) (by decide) (by decide)]
      · intro a ha hne0 hne1
        rw [hoth16 a ha (hne1 hspill)]
        have h1 : rdW s15 a = rdW s10 a := by unfold rdW MachineState.getMem; rw [hmem15]
        have h2 : rdW s9 a = rdW s a := by unfold rdW MachineState.getMem; rw [hmem9]
        rw [h1, hoth10 a ha hne0, h2]
    have hpres16 : ∀ r, WriteCoordPreserved r → s16.getReg r = s.getReg r := fun r hr =>
      (hr16 r).trans ((hr15 r hr.2.2.2.2.2.2.2.1).trans ((hr14 r).trans
        (hreg13_keep r hr.2.1 hr.2.2.1 hr.2.2.2.2.2.2.2.1 hr.2.2.2.2.2.2.2.2)))
    obtain ⟨sf, rf, hpcf, hmof, hbwf, h13f, hpresf⟩ :=
      hfin s16 hpc16 hmo16 hbw16
        ((hr16 .x13).trans ((hr15 .x13 (by decide)).trans ((hr14 .x13).trans
          ((hreg13_keep .x13 (by decide) (by decide) (by decide) (by decide)).trans hx13))))
        ((hr16 .x28).trans ((hr15 .x28 (by decide)).trans ((hr14 .x28).trans hx28_13)))
        hpres16
    exact ⟨sf, GuardedRunsLe.of_exact (((r14.thenDo r15).thenDo r16).thenDo rf),
      hpcf, hmof, hbwf, h13f, hpresf⟩
  · have hge_cond : (s13.getReg .x28).toNat ≤ (s13.getReg .x31).toNat := by
      rw [hx28_13, hx31_val, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]; omega
    obtain ⟨s14, r14, hpc14, hm14, hr14⟩ :=
      step_bgeu_taken_ex (regions := regions) (wcFetch hslice 66 (by decide) hpc13)
        hpc13 hge_cond (pcAt_add_signExtend13_rel (base := base) (fromIdx := 66) (toIdx := 69) (by omega) (by omega))
    have hmem14 : s14.mem = s10.mem := hm14.trans hmem13
    have hmo14 : MemOnlyIn s s14 outPtr (outPtr + 8 * wordsPerVec B) := by
      have hwidx_lt : bs.length / 64 < wordsPerVec B := by unfold wordsPerVec; omega
      intro a ha hdisj
      have h1 : rdW s14 a = rdW s10 a := by unfold rdW MachineState.getMem; rw [hmem14]
      have h2 : rdW s9 a = rdW s a := by unfold rdW MachineState.getMem; rw [hmem9]
      rw [h1, hoth10 a ha (by omega), h2]
    have hbw14 : BitsWritten s14 outPtr (wordsPerVec B)
        (bs ++ encodeFixedLE (m' + 1) (s.getReg .x10).toNat) := by
      refine bitsWritten_write_bits hw (by omega) hm hrem_lt
        (by unfold wordsPerVec; omega) hbuf_lt ?_ (fun hsp => absurd hsp hspill) ?_
      · have : rdW s14 (outPtr + 8 * (bs.length / 64)) = rdW s10 (outPtr + 8 * (bs.length / 64)) := by
          unfold rdW MachineState.getMem; rw [hmem14]
        rw [this]; exact hwr10_eq
      · intro a ha hne0 _
        have h1 : rdW s14 a = rdW s10 a := by unfold rdW MachineState.getMem; rw [hmem14]
        have h2 : rdW s9 a = rdW s a := by unfold rdW MachineState.getMem; rw [hmem9]
        rw [h1, hoth10 a ha hne0, h2]
    have hpres14 : ∀ r, WriteCoordPreserved r → s14.getReg r = s.getReg r := fun r hr =>
      (hr14 r).trans (hreg13_keep r hr.2.1 hr.2.2.1 hr.2.2.2.2.2.2.2.1 hr.2.2.2.2.2.2.2.2)
    obtain ⟨sf, rf, hpcf, hmof, hbwf, h13f, hpresf⟩ :=
      hfin s14 hpc14 hmo14 hbw14
        ((hr14 .x13).trans ((hreg13_keep .x13 (by decide) (by decide) (by decide) (by decide)).trans hx13))
        ((hr14 .x28).trans hx28_13) hpres14
    exact ⟨sf, (GuardedRunsLe.of_exact (r14.thenDo rf)).mono (by omega) (by omega),
      hpcf, hmof, hbwf, h13f, hpresf⟩

-- Sub-lemma 5: Block [53..69] — Write `m`-bit LSB-first remainder (`0 ≤ m < 64`)
private theorem writeCoord_rem {regions : MemoryRegions} {image : Image}
    {base ovfRel outPtr B m : Nat} {bs : List Bool} {s : State}
    (hslice : SliceAt image base (writeCoord2MCode ovfRel))
    (hovf : ovfRel ≤ 500)
    (hbuf : BufOk regions image outPtr (wordsPerVec B) true)
    (hB_lt : B < 2 ^ 58) (hm : m < 64)
    (hrem_lt : (s.getReg .x10).toNat < 2 ^ m)
    (hbs_le : bs.length ≤ B) (hw : BitsWritten s outPtr (wordsPerVec B) bs)
    (hpc : s.pc = pcAt (base + 53))
    (hx12 : s.getReg .x12 = BitVec.ofNat 64 outPtr)
    (hx13 : s.getReg .x13 = BitVec.ofNat 64 bs.length)
    (hx14 : s.getReg .x14 = BitVec.ofNat 64 B)
    (hx28 : s.getReg .x28 = BitVec.ofNat 64 m) :
    (bs.length + m > B ∧
      ∃ sf : State, GuardedRuns regions image s sf 3 3 ∧
        sf.pc = pcAt (base + ovfRel) ∧ sf.mem = s.mem ∧
        (∀ r, WriteCoordPreserved r → sf.getReg r = s.getReg r)) ∨
    (bs.length + m ≤ B ∧
      ∃ sf : State, GuardedRunsLe regions image s sf 17 17 ∧
        sf.pc = pcAt (base + 70) ∧
        MemOnlyIn s sf outPtr (outPtr + 8 * wordsPerVec B) ∧
        BitsWritten sf outPtr (wordsPerVec B) (bs ++ encodeFixedLE m (s.getReg .x10).toNat) ∧
        sf.getReg .x13 = BitVec.ofNat 64 (bs.length + m) ∧
        (∀ r, WriteCoordPreserved r → sf.getReg r = s.getReg r)) := by
  cases m with
  | zero =>
    right
    have heq : s.getReg .x28 = s.getReg .x0 := by rw [hx28, getReg_x0]
    obtain ⟨s1, r1, hpc1, hm1, hr1⟩ :=
      step_beq_taken_ex (regions := regions) (wcFetch hslice 53 (by decide) hpc)
        hpc heq (pcAt_add_signExtend13_rel (base := base) (fromIdx := 53) (toIdx := 70) (by omega) (by omega))
    refine ⟨by omega, s1, (GuardedRunsLe.of_exact r1).mono (by omega) (by omega), hpc1,
      MemOnlyIn.of_mem_eq hm1 _ _, ?_, by rw [hr1 .x13, hx13, Nat.add_zero], fun r _ => hr1 r⟩
    simp only [encodeFixedLE, List.append_nil]
    exact ⟨hw.1, fun i hi b hb => by
      have : rdW s1 (outPtr + 8 * i) = rdW s (outPtr + 8 * i) := by
        unfold rdW MachineState.getMem; rw [hm1]
      rw [this]; exact hw.2 i hi b hb⟩
  | succ m' =>
    have hne : s.getReg .x28 ≠ s.getReg .x0 := by
      rw [hx28, getReg_x0]; intro h
      have := congrArg BitVec.toNat h
      rw [bv64_toNat_eq (by omega), show (0#64).toNat = 0 from rfl] at this
      omega
    obtain ⟨s1, r1, hpc1, hm1, hr1⟩ :=
      step_beq_nt_ex (regions := regions) (wcFetch hslice 53 (by decide) hpc) hpc hne
    obtain ⟨s2, r2, hpc2, hm2, hx6_2, hr2⟩ :=
      step_sub_ex (regions := regions) (wcFetch hslice 54 (by decide) hpc1) hpc1 (by decide)
    have hx6_val : s2.getReg .x6 = BitVec.ofNat 64 (B - bs.length) := by
      rw [hx6_2, hr1 .x14, hr1 .x13, hx14, hx13, bv64_sub_nat hbs_le (by omega)]
    have hx28_2 : s2.getReg .x28 = BitVec.ofNat 64 (m' + 1) :=
      (hr2 .x28 (by decide)).trans ((hr1 .x28).trans hx28)
    by_cases hfit : bs.length + (m' + 1) ≤ B
    · right
      have hge_cond : (s2.getReg .x28).toNat ≤ (s2.getReg .x6).toNat := by
        rw [hx28_2, hx6_val, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]; omega
      obtain ⟨s3, r3, hpc3, hm3, hr3⟩ :=
        step_bltu_nt_ex (regions := regions) (wcFetch hslice 55 (by decide) hpc2) hpc2 hge_cond
      obtain ⟨s4, r4, hpc4, hm4, hx6_4, hr4⟩ :=
        step_srli_ex (regions := regions) (wcFetch hslice 56 (by decide) hpc3) hpc3 (by decide)
      obtain ⟨s5, r5, hpc5, hm5, hx6_5, hr5⟩ :=
        step_slli_ex (regions := regions) (wcFetch hslice 57 (by decide) hpc4) hpc4 (by decide)
      obtain ⟨s6, r6, hpc6, hm6, hx6_6, hr6⟩ :=
        step_add_ex (regions := regions) (wcFetch hslice 58 (by decide) hpc5) hpc5 (by decide)
      have h13_3 : s3.getReg .x13 = BitVec.ofNat 64 bs.length := by
        rw [hr3 .x13, hr2 .x13 (by decide), hr1 .x13, hx13]
      have h12_5 : s5.getReg .x12 = BitVec.ofNat 64 outPtr := by
        rw [hr5 .x12 (by decide), hr4 .x12 (by decide), hr3 .x12, hr2 .x12 (by decide), hr1 .x12, hx12]
      have haddr6 : s6.getReg .x6 = BitVec.ofNat 64 (outPtr + 8 * (bs.length / 64)) := by
        rw [hx6_6, h12_5, hx6_5, hx6_4, h13_3, bv64_widx_byte_addr (by omega)]
      have hwidx_lt : bs.length / 64 < wordsPerVec B := by unfold wordsPerVec; omega
      have hld_addr : s6.getReg .x6 + signExtend12 (0 : BitVec 12) =
          BitVec.ofNat 64 (outPtr + 8 * (bs.length / 64)) := by
        rw [haddr6, sext12_zero, BitVec.add_zero]
      obtain ⟨s7, r7, hpc7, hm7, hx7_7, hr7⟩ :=
        step_ld_buf_ex (regions := regions) (wcFetch hslice 59 (by decide) hpc6)
          hpc6 hbuf.toRead hwidx_lt hld_addr (by decide)
      obtain ⟨s8, r8, hpc8, hm8, hx30_8, hr8⟩ :=
        step_sll_ex (regions := regions) (wcFetch hslice 60 (by decide) hpc7) hpc7 (by decide)
      obtain ⟨s9, r9, hpc9, hm9, hx7_9, hr9⟩ :=
        step_or_ex (regions := regions) (wcFetch hslice 61 (by decide) hpc8) hpc8 (by decide)
      have hsd_addr : s9.getReg .x6 + signExtend12 (0 : BitVec 12) =
          BitVec.ofNat 64 (outPtr + 8 * (bs.length / 64)) := by
        rw [hr9 .x6 (by decide), hr8 .x6 (by decide), hr7 .x6 (by decide),
            haddr6, sext12_zero, BitVec.add_zero]
      obtain ⟨s10, r10, hpc10, hwr10, hoth10, hr10⟩ :=
        step_sd_buf_ex (regions := regions) (wcFetch hslice 62 (by decide) hpc9)
          hpc9 hbuf hwidx_lt hsd_addr
      obtain ⟨s11, r11, hpc11, hm11, hx30_11, hr11⟩ :=
        step_andi_ex (regions := regions) (wcFetch hslice 63 (by decide) hpc10) hpc10 (by decide)
      obtain ⟨s12, r12, hpc12, hm12, hx31_12, hr12⟩ :=
        step_li12_ex (regions := regions) (wcFetch hslice 64 (by decide) hpc11) hpc11 (by decide)
      obtain ⟨s13, r13, hpc13, hm13, hx31_13, hr13⟩ :=
        step_sub_ex (regions := regions) (wcFetch hslice 65 (by decide) hpc12) hpc12 (by decide)
      have hmem9 : s9.mem = s.mem :=
        hm9.trans (hm8.trans (hm7.trans (hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1)))))))
      have hmem13 : s13.mem = s10.mem := hm13.trans (hm12.trans hm11)
      have hreg13_keep : ∀ r, r ≠ .x6 → r ≠ .x7 → r ≠ .x30 → r ≠ .x31 → s13.getReg r = s.getReg r := by
        intro r h6 h7 h30 h31
        rw [hr13 r h31, hr12 r h31, hr11 r h30, hr10 r, hr9 r h7, hr8 r h30, hr7 r h7,
            hr6 r h6, hr5 r h6, hr4 r h6, hr3 r, hr2 r h6, hr1 r]
      have h13_10 : s10.getReg .x13 = BitVec.ofNat 64 bs.length := by
        rw [hr10 .x13, hr9 .x13 (by decide), hr8 .x13 (by decide), hr7 .x13 (by decide),
            hr6 .x13 (by decide), hr5 .x13 (by decide), hr4 .x13 (by decide), h13_3]
      have h10_7 : s7.getReg .x10 = s.getReg .x10 := by
        rw [hr7 .x10 (by decide), hr6 .x10 (by decide), hr5 .x10 (by decide), hr4 .x10 (by decide),
            hr3 .x10, hr2 .x10 (by decide), hr1 .x10]
      have h13_7 : s7.getReg .x13 = BitVec.ofNat 64 bs.length := by
        rw [hr7 .x13 (by decide), hr6 .x13 (by decide), hr5 .x13 (by decide), hr4 .x13 (by decide), h13_3]
      have hwr10_eq : rdW s10 (outPtr + 8 * (bs.length / 64)) =
          rdW s (outPtr + 8 * (bs.length / 64)) ||| (s.getReg .x10 <<< (bs.length % 64)) := by
        rw [hwr10, hx7_9, hr8 .x7 (by decide), hx7_7, hx30_8, h10_7, h13_7, bv64_toNat_eq (by omega)]
        congr 1; unfold rdW MachineState.getMem; rw [hm6, hm5, hm4, hm3, hm2, hm1]
      have haddr13 : s13.getReg .x6 = BitVec.ofNat 64 (outPtr + 8 * (bs.length / 64)) :=
        (hr13 .x6 (by decide)).trans ((hr12 .x6 (by decide)).trans ((hr11 .x6 (by decide)).trans
          ((hr10 .x6).trans ((hr9 .x6 (by decide)).trans ((hr8 .x6 (by decide)).trans
            ((hr7 .x6 (by decide)).trans haddr6))))))
      have hx31_val : s13.getReg .x31 = BitVec.ofNat 64 (64 - bs.length % 64) := by
        rw [hx31_13, hx31_12, show signExtend12 (64 : BitVec 12) = BitVec.ofNat 64 64 by decide,
            hr12 .x30 (by decide), hx30_11, h13_10,
            bv64_andi63 (by omega), bv64_sub_nat (by omega) (by decide)]
      have hx28_13 : s13.getReg .x28 = BitVec.ofNat 64 (m' + 1) :=
        (hreg13_keep .x28 (by decide) (by decide) (by decide) (by decide)).trans hx28
      have r_pre : GuardedRuns regions image s s13 13 13 :=
        ((((((((((((r1.thenDo r2).thenDo r3).thenDo r4).thenDo r5).thenDo r6).thenDo r7).thenDo r8).thenDo r9).thenDo r10).thenDo r11).thenDo r12).thenDo r13)
      obtain ⟨sf, rf, hpcf, hmof, hbwf, h13f, hpresf⟩ :=
        writeCoord_rem_spill hslice hbuf hB_lt hm hrem_lt hfit hw hpc13 hmem9 hmem13
          hwr10_eq hoth10 hx13 haddr13 hx31_val hx28_13 hreg13_keep
      exact ⟨hfit, sf, (GuardedRunsLe.of_exact r_pre).thenDo rf, hpcf, hmof, hbwf, h13f, hpresf⟩
    · left
      have hlt_cond : (s2.getReg .x6).toNat < (s2.getReg .x28).toNat := by
        rw [hx6_val, hx28_2, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]; omega
      obtain ⟨s3, r3, hpc3, hm3, hr3⟩ :=
        step_bltu_taken_ex (regions := regions) (wcFetch hslice 55 (by decide) hpc2)
          hpc2 hlt_cond (pcAt_add_signExtend13_rel (base := base) (fromIdx := 55) (toIdx := ovfRel) (by omega) (by omega))
      exact ⟨by omega, s3, (r1.thenDo r2).thenDo r3, hpc3, hm3.trans (hm2.trans hm1),
        fun r ⟨_, h6, _, _, _, _, _, _, _⟩ => (hr3 r).trans ((hr2 r h6).trans (hr1 r))⟩

-- Helper for `writeCoord2M_spec`: Mode 1 (`Shifted-3`) path from `base + 19`
private theorem writeCoord2M_shifted3 {regions : MemoryRegions} {image : Image}
    {base ovfRel outPtr B sh u : Nat} {cent : Bool} {bs : List Bool} {s s1 : State}
    (hslice : SliceAt image base (writeCoord2MCode ovfRel))
    (hovf : ovfRel ≤ 500)
    (hbuf : BufOk regions image outPtr (wordsPerVec B) true)
    (hB_lt : B < 2 ^ 58) (hsh : sh < 64)
    (hQ_lt : u / 2 ^ sh < 2 ^ 64) (hbs_le : bs.length ≤ B)
    (r1 : GuardedRuns regions image s s1 6 6)
    (hm1 : s1.mem = s.mem) (hpc1' : s1.pc = pcAt (base + 19))
    (hbw1 : BitsWritten s1 outPtr (wordsPerVec B) bs)
    (hx5_1 : s1.getReg .x5 = BitVec.ofNat 64 (u / 2 ^ sh))
    (hrem1 : (s1.getReg .x10).toNat = u % 2 ^ sh)
    (hx28_1 : s1.getReg .x28 = BitVec.ofNat 64 sh)
    (h13_1 : s1.getReg .x13 = BitVec.ofNat 64 bs.length)
    (hx12 : s.getReg .x12 = BitVec.ofNat 64 outPtr)
    (hx14 : s.getReg .x14 = BitVec.ofNat 64 B)
    (hpres1 : ∀ r, WriteCoordPreserved r → s1.getReg r = s.getReg r) :
    let code := encodeCoord2M ⟨sh, .shifted3, cent⟩ u
    (bs.length + code.length > B ∧
      ∃ sf : State,
        GuardedRunsLe regions image s sf (42 + 10 * (B - bs.length)) (42 + 10 * (B - bs.length)) ∧
        sf.pc = pcAt (base + ovfRel) ∧
        MemOnlyIn s sf outPtr (outPtr + 8 * wordsPerVec B) ∧
        (∀ r, WriteCoordPreserved r → sf.getReg r = s.getReg r)) ∨
    (bs.length + code.length ≤ B ∧
      ∃ sf : State,
        GuardedRunsLe regions image s sf
          (42 + 10 * (code.length - sh - 1)) (42 + 10 * (code.length - sh - 1)) ∧
        sf.pc = pcAt (base + 70) ∧
        MemOnlyIn s sf outPtr (outPtr + 8 * wordsPerVec B) ∧
        BitsWritten sf outPtr (wordsPerVec B) (bs ++ code) ∧
        sf.getReg .x13 = BitVec.ofNat 64 (bs.length + code.length) ∧
        (∀ r, WriteCoordPreserved r → sf.getReg r = s.getReg r)) := by
  dsimp only
  set Q := u / 2 ^ sh
  have hrem_lt : (s1.getReg .x10).toNat < 2 ^ sh := by
    rw [hrem1]; exact Nat.mod_lt u (Nat.two_pow_pos sh)
  have hcode_eq : encodeCoord2M ⟨sh, .shifted3, cent⟩ u =
      encodeShifted3 Q ++ encodeFixedLE sh (s1.getReg .x10).toNat := by
    unfold encodeCoord2M; dsimp only; rw [hrem1]
  have hclen : (encodeCoord2M ⟨sh, .shifted3, cent⟩ u).length = (if Q < 3 then 2 else Q) + sh := by
    rw [hcode_eq, List.length_append, encodeShifted3_length, encodeFixedLE_length]
  obtain ⟨s1a, r1a, hpc1a, hm1a, hx6_1a, hr1a⟩ :=
    step_li12_ex (regions := regions) (wcFetch hslice 19 (by decide) hpc1') hpc1' (by decide)
  have hx6_3 : s1a.getReg .x6 = BitVec.ofNat 64 3 := by
    rw [hx6_1a, show signExtend12 (3 : BitVec 12) = BitVec.ofNat 64 3 by decide]
  have hx5_1a : s1a.getReg .x5 = BitVec.ofNat 64 Q := (hr1a .x5 (by decide)).trans hx5_1
  have hbw1a : BitsWritten s1a outPtr (wordsPerVec B) bs :=
    ⟨hbw1.1, fun i hi b hb => by
      have : rdW s1a (outPtr + 8 * i) = rdW s1 (outPtr + 8 * i) := by
        unfold rdW MachineState.getMem; rw [hm1a]
      rw [this]; exact hbw1.2 i hi b hb⟩
  by_cases hQ3 : Q < 3
  · have hlt_cond : (s1a.getReg .x5).toNat < (s1a.getReg .x6).toNat := by
      rw [hx5_1a, hx6_3, bv64_toNat_eq hQ_lt, bv64_toNat_eq (by decide)]; exact hQ3
    obtain ⟨s1b, r1b, hpc1b, hm1b, hr1b⟩ :=
      step_bgeu_nt_ex (regions := regions) (wcFetch hslice 20 (by decide) hpc1a) hpc1a hlt_cond
    have hbw1b : BitsWritten s1b outPtr (wordsPerVec B) bs :=
      ⟨hbw1a.1, fun i hi b hb => by
        have : rdW s1b (outPtr + 8 * i) = rdW s1a (outPtr + 8 * i) := by
          unfold rdW MachineState.getMem; rw [hm1b]
        rw [this]; exact hbw1a.2 i hi b hb⟩
    have hpres1b : ∀ r, WriteCoordPreserved r → s1b.getReg r = s.getReg r := fun r hr =>
      (hr1b r).trans ((hr1a r hr.2.1).trans (hpres1 r hr))
    have hm1b_all : s1b.mem = s.mem := hm1b.trans (hm1a.trans hm1)
    have r1b_all : GuardedRuns regions image s s1b 8 8 := (r1.thenDo r1a).thenDo r1b
    rcases writeCoord_s3_small hslice hovf hbuf hB_lt hQ3 hbs_le hbw1b hpc1b
        ((hr1b .x5).trans hx5_1a) ((hpres1b .x12 (by decide)).trans hx12)
        ((hr1b .x13).trans ((hr1a .x13 (by decide)).trans h13_1))
        ((hpres1b .x14 (by decide)).trans hx14) with
      ⟨hov, sf, rf, hpcf, hmf, hpresf⟩ | ⟨hfit1, s2, r2, hpc2, hmo2, hbw2, h13_2, h10_2, h28_2, hpres2⟩
    · left; simp only [hQ3, ↓reduceIte] at hclen
      exact ⟨by rw [hclen]; omega, sf,
        (GuardedRunsLe.of_exact (r1b_all.thenDo rf)).mono (by omega) (by omega),
        hpcf, MemOnlyIn.of_mem_eq (hmf.trans hm1b_all) _ _,
        fun r hr => (hpresf r hr).trans (hpres1b r hr)⟩
    · have h10_1b : s1b.getReg .x10 = s1.getReg .x10 := (hr1b .x10).trans (hr1a .x10 (by decide))
      have h28_1b : s1b.getReg .x28 = BitVec.ofNat 64 sh :=
        (hr1b .x28).trans ((hr1a .x28 (by decide)).trans hx28_1)
      have hlen2 : (bs ++ encodeShifted3 Q).length = bs.length + 2 := by
        rw [List.length_append, encodeShifted3_length]; simp only [hQ3, ↓reduceIte]
      rcases writeCoord_rem hslice hovf hbuf hB_lt hsh (by rw [h10_2, h10_1b]; exact hrem_lt)
          (by rw [hlen2]; exact hfit1) hbw2 hpc2 ((hpres2 .x12 (by decide)).trans ((hpres1b .x12 (by decide)).trans hx12))
          (by rw [hlen2]; exact h13_2) ((hpres2 .x14 (by decide)).trans ((hpres1b .x14 (by decide)).trans hx14))
          (h28_2.trans h28_1b) with
        ⟨hov2, sf, rf, hpcf, hmf, hpresf⟩ | ⟨hfit2, sf, rf, hpcf, hmof, hbwf, h13f, hpresf⟩
      · left; rw [hlen2] at hov2; simp only [hQ3, ↓reduceIte] at hclen
        exact ⟨by rw [hclen]; omega, sf,
          (((GuardedRunsLe.of_exact r1b_all).thenDo r2).thenDo (GuardedRunsLe.of_exact rf)).mono
            (by omega) (by omega),
          hpcf, (MemOnlyIn.of_mem_eq hm1b_all _ _).trans (hmo2.trans (MemOnlyIn.of_mem_eq hmf _ _)),
          fun r hr => (hpresf r hr).trans ((hpres2 r hr).trans (hpres1b r hr))⟩
      · right; rw [hlen2] at hfit2 h13f; simp only [hQ3, ↓reduceIte] at hclen; rw [h10_2, h10_1b] at hbwf
        exact ⟨by rw [hclen]; omega, sf,
          (((GuardedRunsLe.of_exact r1b_all).thenDo r2).thenDo rf).mono (by omega) (by omega),
          hpcf, (MemOnlyIn.of_mem_eq hm1b_all _ _).trans (hmo2.trans hmof),
          by simpa only [hcode_eq, List.append_assoc] using hbwf,
          by rw [h13f, hclen]; congr 1; omega,
          fun r hr => (hpresf r hr).trans ((hpres2 r hr).trans (hpres1b r hr))⟩
  · have hQ_ge3 : 3 ≤ Q := Nat.le_of_not_lt hQ3
    have hge_cond : (s1a.getReg .x6).toNat ≤ (s1a.getReg .x5).toNat := by
      rw [hx6_3, hx5_1a, bv64_toNat_eq (by decide), bv64_toNat_eq hQ_lt]; exact hQ_ge3
    obtain ⟨s1b, r1b, hpc1b, hm1b, hr1b⟩ :=
      step_bgeu_taken_ex (regions := regions) (wcFetch hslice 20 (by decide) hpc1a)
        hpc1a hge_cond (pcAt_add_signExtend13_rel (base := base) (fromIdx := 20) (toIdx := 38) (by omega) (by omega))
    have hbw1b : BitsWritten s1b outPtr (wordsPerVec B) bs :=
      ⟨hbw1a.1, fun i hi b hb => by
        have : rdW s1b (outPtr + 8 * i) = rdW s1a (outPtr + 8 * i) := by
          unfold rdW MachineState.getMem; rw [hm1b]
        rw [this]; exact hbw1a.2 i hi b hb⟩
    have hpres1b : ∀ r, WriteCoordPreserved r → s1b.getReg r = s.getReg r := fun r hr =>
      (hr1b r).trans ((hr1a r hr.2.1).trans (hpres1 r hr))
    have hm1b_all : s1b.mem = s.mem := hm1b.trans (hm1a.trans hm1)
    have r1b_all : GuardedRuns regions image s s1b 8 8 := (r1.thenDo r1a).thenDo r1b
    rcases writeCoord_s3_large hslice hovf hbuf hB_lt hQ_ge3 hQ_lt hbs_le hbw1b hpc1b
        ((hr1b .x5).trans hx5_1a) ((hpres1b .x12 (by decide)).trans hx12)
        ((hr1b .x13).trans ((hr1a .x13 (by decide)).trans h13_1))
        ((hpres1b .x14 (by decide)).trans hx14) with
      ⟨hov, sf, rf, hpcf, hmf, hpresf⟩ | ⟨hfit1, s2, r2, hpc2, hmo2, hbw2, h13_2, h10_2, h28_2, hpres2⟩
    · left; simp only [hQ3, ↓reduceIte] at hclen
      exact ⟨by rw [hclen]; omega, sf,
        (GuardedRunsLe.of_exact (r1b_all.thenDo rf)).mono (by omega) (by omega),
        hpcf, MemOnlyIn.of_mem_eq (hmf.trans hm1b_all) _ _,
        fun r hr => (hpresf r hr).trans (hpres1b r hr)⟩
    · have h10_1b : s1b.getReg .x10 = s1.getReg .x10 := (hr1b .x10).trans (hr1a .x10 (by decide))
      have h28_1b : s1b.getReg .x28 = BitVec.ofNat 64 sh :=
        (hr1b .x28).trans ((hr1a .x28 (by decide)).trans hx28_1)
      have hlen2 : (bs ++ encodeShifted3 Q).length = bs.length + Q := by
        rw [List.length_append, encodeShifted3_length]; simp only [hQ3, ↓reduceIte]
      rcases writeCoord_rem hslice hovf hbuf hB_lt hsh (by rw [h10_2, h10_1b]; exact hrem_lt)
          (by rw [hlen2]; exact hfit1) hbw2 hpc2 ((hpres2 .x12 (by decide)).trans ((hpres1b .x12 (by decide)).trans hx12))
          (by rw [hlen2]; exact h13_2) ((hpres2 .x14 (by decide)).trans ((hpres1b .x14 (by decide)).trans hx14))
          (h28_2.trans h28_1b) with
        ⟨hov2, sf, rf, hpcf, hmf, hpresf⟩ | ⟨hfit2, sf, rf, hpcf, hmof, hbwf, h13f, hpresf⟩
      · left; rw [hlen2] at hov2; simp only [hQ3, ↓reduceIte] at hclen
        exact ⟨by rw [hclen]; omega, sf,
          (GuardedRunsLe.of_exact ((r1b_all.thenDo r2).thenDo rf)).mono (by omega) (by omega),
          hpcf, (MemOnlyIn.of_mem_eq hm1b_all _ _).trans (hmo2.trans (MemOnlyIn.of_mem_eq hmf _ _)),
          fun r hr => (hpresf r hr).trans ((hpres2 r hr).trans (hpres1b r hr))⟩
      · right; rw [hlen2] at hfit2 h13f; simp only [hQ3, ↓reduceIte] at hclen; rw [h10_2, h10_1b] at hbwf
        exact ⟨by rw [hclen]; omega, sf,
          ((GuardedRunsLe.of_exact (r1b_all.thenDo r2)).thenDo rf).mono (by omega) (by omega),
          hpcf, (MemOnlyIn.of_mem_eq hm1b_all _ _).trans (hmo2.trans hmof),
          by simpa only [hcode_eq, List.append_assoc] using hbwf,
          by rw [h13f, hclen]; congr 1; omega,
          fun r hr => (hpresf r hr).trans ((hpres2 r hr).trans (hpres1b r hr))⟩

/-- **Master `writeCoord2MCode` Specification (Exact Bit-for-Bit Match with `encodeCoord2M`):**
- If `bs.length + (encodeCoord2M cp u).length ≤ B`:
  falls through to `base + 70` in `≤ 42 + 10 * ((encodeCoord2M cp u).length - cp.shift - 1)` cycles,
  writing `bs ++ encodeCoord2M cp u` with canonical zero-padding (`BitsWritten`) and strict
  `MemOnlyIn s sf outPtr (outPtr + 8 * wordsPerVec B)`.
- If `bs.length + (encodeCoord2M cp u).length > B`:
  jumps to `base + ovfRel` in `≤ 42 + 10 * (B - bs.length)` cycles with strict `MemOnlyIn` framing. -/
theorem writeCoord2M_spec {regions : MemoryRegions} {image : Image}
    {base ovfRel outPtr B : Nat} {cp : RiceCoordParam} {bs : List Bool} {s : State}
    (hslice : SliceAt image base (writeCoord2MCode ovfRel))
    (hovf : ovfRel ≤ 500)
    (hbuf : BufOk regions image outPtr (wordsPerVec B) true)
    (hB_lt : B < 2 ^ 58) (hsh : cp.shift < 64)
    (hbs_le : bs.length ≤ B) (hw : BitsWritten s outPtr (wordsPerVec B) bs)
    (hpc : s.pc = pcAt base)
    (hx12 : s.getReg .x12 = BitVec.ofNat 64 outPtr)
    (hx13 : s.getReg .x13 = BitVec.ofNat 64 bs.length)
    (hx14 : s.getReg .x14 = BitVec.ofNat 64 B)
    (hx28 : s.getReg .x28 = BitVec.ofNat 64 cp.shift)
    (hx29 : s.getReg .x29 = match cp.mode with | .unary => 0#64 | .shifted3 => 1#64) :
    let u := (s.getReg .x10).toNat
    let code := encodeCoord2M cp u
    (bs.length + code.length > B ∧
      ∃ sf : State,
        GuardedRunsLe regions image s sf (42 + 10 * (B - bs.length)) (42 + 10 * (B - bs.length)) ∧
        sf.pc = pcAt (base + ovfRel) ∧
        MemOnlyIn s sf outPtr (outPtr + 8 * wordsPerVec B) ∧
        (∀ r, WriteCoordPreserved r → sf.getReg r = s.getReg r)) ∨
    (bs.length + code.length ≤ B ∧
      ∃ sf : State,
        GuardedRunsLe regions image s sf
          (42 + 10 * (code.length - cp.shift - 1)) (42 + 10 * (code.length - cp.shift - 1)) ∧
        sf.pc = pcAt (base + 70) ∧
        MemOnlyIn s sf outPtr (outPtr + 8 * wordsPerVec B) ∧
        BitsWritten sf outPtr (wordsPerVec B) (bs ++ code) ∧
        sf.getReg .x13 = BitVec.ofNat 64 (bs.length + code.length) ∧
        (∀ r, WriteCoordPreserved r → sf.getReg r = s.getReg r)) := by
  dsimp only
  set u := (s.getReg .x10).toNat
  set Q := u / 2 ^ cp.shift
  have hQ_lt : Q < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (s.getReg .x10).isLt
  have hpc0 : s.pc = pcAt (base + 0) := hpc
  obtain ⟨s1, r1, hpc1, hm1, hx5_1, hrem1, hx28_1, hpres1, hx13_1⟩ :=
    writeCoord_split hslice hsh hpc0 hx28 hx29
  have hbw1 : BitsWritten s1 outPtr (wordsPerVec B) bs :=
    ⟨hw.1, fun i hi b hb => by
      have : rdW s1 (outPtr + 8 * i) = rdW s (outPtr + 8 * i) := by
        unfold rdW MachineState.getMem; rw [hm1]
      rw [this]; exact hw.2 i hi b hb⟩
  have h12_1 : s1.getReg .x12 = BitVec.ofNat 64 outPtr :=
    (hpres1 .x12 (by decide)).trans hx12
  have h14_1 : s1.getReg .x14 = BitVec.ofNat 64 B :=
    (hpres1 .x14 (by decide)).trans hx14
  have h13_1 : s1.getReg .x13 = BitVec.ofNat 64 bs.length := hx13_1.trans hx13
  have hrem_lt : (s1.getReg .x10).toNat < 2 ^ cp.shift := by
    rw [hrem1]; exact Nat.mod_lt u (Nat.two_pow_pos cp.shift)
  rcases cp with ⟨sh, mode, cent⟩
  dsimp only at hsh hx28 hx29 u Q hQ_lt r1 hpc1 hx5_1 hrem1 hx28_1 hrem_lt ⊢
  cases mode with
  | unary =>
    have hpc1' : s1.pc = pcAt (base + 6) := hpc1
    have hcode_eq : encodeCoord2M ⟨sh, .unary, cent⟩ u =
        encodeUnary0 Q ++ encodeFixedLE sh (s1.getReg .x10).toNat := by
      unfold encodeCoord2M; dsimp only; rw [hrem1]
    have hclen : (encodeCoord2M ⟨sh, .unary, cent⟩ u).length = Q + 1 + sh := by
      rw [hcode_eq, List.length_append, encodeUnary0_length, encodeFixedLE_length]
    rcases writeCoord_unary hslice hovf hbuf hB_lt hQ_lt hbs_le hbw1 hpc1' hx5_1 h12_1 h13_1 h14_1 with
      ⟨hov, sf, rf, hpcf, hmf, hpresf⟩ | ⟨hfit1, s2, r2, hpc2, hmo2, hbw2, h13_2, h10_2, h28_2, hpres2⟩
    · left
      exact ⟨by rw [hclen]; omega, sf,
        (GuardedRunsLe.of_exact (r1.thenDo rf)).mono (by omega) (by omega),
        hpcf, MemOnlyIn.of_mem_eq (hmf.trans hm1) _ _,
        fun r hr => (hpresf r hr).trans (hpres1 r hr)⟩
    · have h12_2 : s2.getReg .x12 = BitVec.ofNat 64 outPtr := (hpres2 .x12 (by decide)).trans h12_1
      have h14_2 : s2.getReg .x14 = BitVec.ofNat 64 B := (hpres2 .x14 (by decide)).trans h14_1
      have hlen2 : (bs ++ encodeUnary0 Q).length = bs.length + (Q + 1) := by
        rw [List.length_append, encodeUnary0_length]
      rcases writeCoord_rem hslice hovf hbuf hB_lt hsh (by rw [h10_2]; exact hrem_lt)
          (by rw [hlen2]; exact hfit1) hbw2 hpc2 h12_2 (by rw [hlen2]; exact h13_2) h14_2
          (h28_2.trans hx28_1) with
        ⟨hov2, sf, rf, hpcf, hmf, hpresf⟩ | ⟨hfit2, sf, rf, hpcf, hmof, hbwf, h13f, hpresf⟩
      · left
        rw [hlen2] at hov2
        exact ⟨by rw [hclen]; omega, sf,
          (GuardedRunsLe.of_exact ((r1.thenDo r2).thenDo rf)).mono (by omega) (by omega),
          hpcf, (MemOnlyIn.of_mem_eq hm1 _ _).trans (hmo2.trans (MemOnlyIn.of_mem_eq hmf _ _)),
          fun r hr => (hpresf r hr).trans ((hpres2 r hr).trans (hpres1 r hr))⟩
      · right
        rw [hlen2] at hfit2 h13f
        rw [h10_2] at hbwf
        exact ⟨by rw [hclen]; omega, sf,
          ((GuardedRunsLe.of_exact (r1.thenDo r2)).thenDo rf).mono (by omega) (by omega),
          hpcf, (MemOnlyIn.of_mem_eq hm1 _ _).trans (hmo2.trans hmof),
          by simpa only [hcode_eq, List.append_assoc] using hbwf,
          by rw [h13f, hclen]; congr 1; omega,
          fun r hr => (hpresf r hr).trans ((hpres2 r hr).trans (hpres1 r hr))⟩
  | shifted3 =>
    exact writeCoord2M_shifted3 hslice hovf hbuf hB_lt hsh hQ_lt hbs_le r1 hm1 hpc1 hbw1
      hx5_1 hrem1 hx28_1 h13_1 hx12 hx14 hpres1

end Compressor.Babai
