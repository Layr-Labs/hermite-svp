import Submission.Step0.S8Svp28

/-!
# Relocatable `UVec-DBKZ(28)` Primal Driver (`Step0UVec28`)

100% relocatable over abstract `(regions : MemoryRegions)`, `(image : Image)`, `(myBase : Nat)`,
zero hardcoded PCs, preserving ALL `IsCalleeSaved`:
1. **`s8Pro8`** (`17` instrs) & **`s8Epi8`** (`10` instrs): reusable 8-register (`ra, x18..x25`)
   save/restore prologue & epilogue (preserving `x10..x13` across epilogue!).
2. **`fpUVec28PrimalCode`** (`72` instrs, save frame `[512..584)`): executes full `UVec-DBKZ(28, tours)`
   on sub-block `[a, a + n)` (`29 ≤ n ≤ 65`, `tours ∈ {2, 4}`):
   - Initial `fpLLLRange(sb, k, a, a + n, 0, 0)`,
   - `tours` tours of forward sweep `i = 0 .. n - 28` (`fpS8Primal28(a + i, 28)` + `fpSizeRedRng(a + i, a + i + 1)`)
     followed by backward sweep `i = n - 28 .. 0` (`fpS8Dual28(a + i, 28)`),
   - Final `fpS8Primal28(a, 28)` + `fpSizeRedRng(a, a + 1)`.
   Used BOTH for small-`k` (`29 ≤ k ≤ 39`, `tours = 2`) AND for `40 ≤ m ≤ 65` suffix-freezing (`tours = 4`).

Zero `sorry`, zero `native_decide`, zero bare `by simp`.
-/

set_option autoImplicit false
set_option maxRecDepth 2048
set_option maxHeartbeats 1200000

namespace Submission.Step0

open HermiteSVP.Riscv HermiteSVP.RiscvCandidate RiscvZkvm.Rv64 RiscvZkvm.Interpreter
open Submission.Common

-- =====================================================================
-- Section 1: Reusable 8-Register Prologue/Epilogue (`s8Pro8` / `s8Epi8`)
-- =====================================================================

/-- 8-register (`ra, x18..x25`) prologue saving to `[sb + OFF_S0_STK + off, +72)` (`17` instrs).
Copies `(x10, x11, x12, x13, x14)` into `(x19, x20, x21, x22, x23)` and sets `x18 = sb + OFF_S0_STK`. -/
def s8Pro8 (off : Nat) : List Instruction :=
  [ .base (.LUI  .x5  (BitVec.ofNat 20 0x0C0))
  , .base (.ADD  .x5  .x10 .x5)
  , .base (.SD   .x5  .x1  (BitVec.ofNat 12 (off + 0)))
  , .base (.SD   .x5  .x18 (BitVec.ofNat 12 (off + 8)))
  , .base (.SD   .x5  .x19 (BitVec.ofNat 12 (off + 16)))
  , .base (.SD   .x5  .x20 (BitVec.ofNat 12 (off + 24)))
  , .base (.SD   .x5  .x21 (BitVec.ofNat 12 (off + 32)))
  , .base (.SD   .x5  .x22 (BitVec.ofNat 12 (off + 40)))
  , .base (.SD   .x5  .x23 (BitVec.ofNat 12 (off + 48)))
  , .base (.SD   .x5  .x24 (BitVec.ofNat 12 (off + 56)))
  , .base (.SD   .x5  .x25 (BitVec.ofNat 12 (off + 64)))
  , .base (.ADDI .x18 .x5  (0 : BitVec 12))
  , .base (.ADDI .x19 .x10 (0 : BitVec 12))
  , .base (.ADDI .x20 .x11 (0 : BitVec 12))
  , .base (.ADDI .x21 .x12 (0 : BitVec 12))
  , .base (.ADDI .x22 .x13 (0 : BitVec 12))
  , .base (.ADDI .x23 .x14 (0 : BitVec 12))
  ]

/-- 8-register (`ra, x18..x25`) epilogue restoring from `[x18 + off, +72)` & returning (`10` instrs).
Preserves return registers `x10, x11, x12, x13`! -/
def s8Epi8 (off : Nat) : List Instruction :=
  [ .base (.LD   .x1  .x18 (BitVec.ofNat 12 (off + 0)))
  , .base (.LD   .x25 .x18 (BitVec.ofNat 12 (off + 64)))
  , .base (.LD   .x24 .x18 (BitVec.ofNat 12 (off + 56)))
  , .base (.LD   .x23 .x18 (BitVec.ofNat 12 (off + 48)))
  , .base (.LD   .x22 .x18 (BitVec.ofNat 12 (off + 40)))
  , .base (.LD   .x21 .x18 (BitVec.ofNat 12 (off + 32)))
  , .base (.LD   .x20 .x18 (BitVec.ofNat 12 (off + 24)))
  , .base (.LD   .x19 .x18 (BitVec.ofNat 12 (off + 16)))
  , .base (.LD   .x18 .x18 (BitVec.ofNat 12 (off + 8)))
  , .base (.JALR .x0  .x1  (0 : BitVec 12))
  ]

theorem s8Pro8_spec {regions : MemoryRegions} {image : Image}
    {base sb off a1 a2 a3 a4 ret : Nat} {s0 : State}
    (hsl : SliceAt image base (s8Pro8 off)) (mem : Step0Mem regions image sb)
    (hoff8 : off % 8 = 0) (hoff_hi : off + 72 ≤ 2048)
    (hpc : s0.pc = pcAt base) (hra : s0.getReg .x1 = pcAt ret)
    (hx10 : s0.getReg .x10 = BitVec.ofNat 64 sb) (hx11 : s0.getReg .x11 = BitVec.ofNat 64 a1)
    (hx12 : s0.getReg .x12 = BitVec.ofNat 64 a2) (hx13 : s0.getReg .x13 = BitVec.ofNat 64 a3)
    (hx14 : s0.getReg .x14 = BitVec.ofNat 64 a4) :
    ∃ s1 : State, GuardedRuns regions image s0 s1 17 17 ∧
      s1.pc = pcAt (base + 17) ∧
      MemExcept s0 s1 (fun a => InRange a (sb + OFF_S0_STK + off) (sb + OFF_S0_STK + off + 72)) ∧
      s1.getReg .x18 = BitVec.ofNat 64 (sb + OFF_S0_STK) ∧
      s1.getReg .x19 = BitVec.ofNat 64 sb ∧ s1.getReg .x20 = BitVec.ofNat 64 a1 ∧
      s1.getReg .x21 = BitVec.ofNat 64 a2 ∧ s1.getReg .x22 = BitVec.ofNat 64 a3 ∧
      s1.getReg .x23 = BitVec.ofNat 64 a4 ∧
      (∀ r, IsCalleeSaved r → r ≠ .x1 → r ≠ .x18 → r ≠ .x19 → r ≠ .x20 → r ≠ .x21 →
        r ≠ .x22 → r ≠ .x23 → r ≠ .x24 → r ≠ .x25 → s1.getReg r = s0.getReg r) ∧
      (∀ i < 9, rdW s1 (sb + OFF_S0_STK + off + 8 * i) =
        match i with | 0 => pcAt ret | 1 => s0.getReg .x18 | 2 => s0.getReg .x19
                     | 3 => s0.getReg .x20 | 4 => s0.getReg .x21 | 5 => s0.getReg .x22
                     | 6 => s0.getReg .x23 | 7 => s0.getReg .x24 | _ => s0.getReg .x25) := by
  have hsb := mem.hsb_lt
  have hstk : BufOk regions image (sb + OFF_S0_STK + off) 9 true := by
    have h := mem.sub_bufOk (byteOff := OFF_S0_STK + off) (words := 9)
      (by unfold OFF_S0_STK; omega) (by unfold OFF_S0_STK REGION_AB_BYTES; omega)
    rwa [← Nat.add_assoc] at h
  have hfl : ∀ t < 17, t < (s8Pro8 off).length := fun t ht => ht
  obtain ⟨p0, r0, hp0, hm0, h5_0, hr0⟩ := step_lui_ex (regions := regions) (fetch_of_slice hsl (k := 0) (hfl 0 (by decide)) hpc) hpc (by decide)
  obtain ⟨p1, r1, hp1, hm1, h5_1, hr1⟩ := step_add_ex (regions := regions) (fetch_of_slice hsl (k := 1) (hfl 1 (by decide)) hp0) hp0 (by decide)
  have h5_stk : p1.getReg .x5 = BitVec.ofNat 64 (sb + OFF_S0_STK) := by
    rw [h5_1, hr0 .x10 (by decide), hx10, h5_0, s8m_lui_0C0, bv64_add]
  have ha_i : ∀ i < 9, BitVec.ofNat 64 (sb + OFF_S0_STK) + signExtend12 (BitVec.ofNat 12 (off + 8 * i)) =
      BitVec.ofNat 64 (sb + OFF_S0_STK + off + 8 * i) := fun i hi => by
    rw [s8m_sext12 (by omega), bv64_add]; congr 1; omega
  obtain ⟨s1, rs1, hps1, hw1, hf1, hrs1⟩ := step_sd_buf_ex (regions := regions) (i := 0) (fetch_of_slice hsl (k := 2) (hfl 2 (by decide)) hp1) hp1 hstk (by decide) (by rw [h5_stk]; exact ha_i 0 (by decide))
  obtain ⟨s2, rs2, hps2, hw2, hf2, hrs2⟩ := step_sd_buf_ex (regions := regions) (i := 1) (fetch_of_slice hsl (k := 3) (hfl 3 (by decide)) hps1) hps1 hstk (by decide) (by rw [hrs1 .x5, h5_stk]; exact ha_i 1 (by decide))
  obtain ⟨s3, rs3, hps3, hw3, hf3, hrs3⟩ := step_sd_buf_ex (regions := regions) (i := 2) (fetch_of_slice hsl (k := 4) (hfl 4 (by decide)) hps2) hps2 hstk (by decide) (by rw [hrs2 .x5, hrs1 .x5, h5_stk]; exact ha_i 2 (by decide))
  obtain ⟨s4, rs4, hps4, hw4, hf4, hrs4⟩ := step_sd_buf_ex (regions := regions) (i := 3) (fetch_of_slice hsl (k := 5) (hfl 5 (by decide)) hps3) hps3 hstk (by decide) (by rw [hrs3 .x5, hrs2 .x5, hrs1 .x5, h5_stk]; exact ha_i 3 (by decide))
  obtain ⟨s5, rs5, hps5, hw5, hf5, hrs5⟩ := step_sd_buf_ex (regions := regions) (i := 4) (fetch_of_slice hsl (k := 6) (hfl 6 (by decide)) hps4) hps4 hstk (by decide) (by rw [hrs4 .x5, hrs3 .x5, hrs2 .x5, hrs1 .x5, h5_stk]; exact ha_i 4 (by decide))
  obtain ⟨s6, rs6, hps6, hw6, hf6, hrs6⟩ := step_sd_buf_ex (regions := regions) (i := 5) (fetch_of_slice hsl (k := 7) (hfl 7 (by decide)) hps5) hps5 hstk (by decide) (by rw [hrs5 .x5, hrs4 .x5, hrs3 .x5, hrs2 .x5, hrs1 .x5, h5_stk]; exact ha_i 5 (by decide))
  obtain ⟨s7, rs7, hps7, hw7, hf7, hrs7⟩ := step_sd_buf_ex (regions := regions) (i := 6) (fetch_of_slice hsl (k := 8) (hfl 8 (by decide)) hps6) hps6 hstk (by decide) (by rw [hrs6 .x5, hrs5 .x5, hrs4 .x5, hrs3 .x5, hrs2 .x5, hrs1 .x5, h5_stk]; exact ha_i 6 (by decide))
  obtain ⟨s8, rs8, hps8, hw8, hf8, hrs8⟩ := step_sd_buf_ex (regions := regions) (i := 7) (fetch_of_slice hsl (k := 9) (hfl 9 (by decide)) hps7) hps7 hstk (by decide) (by rw [hrs7 .x5, hrs6 .x5, hrs5 .x5, hrs4 .x5, hrs3 .x5, hrs2 .x5, hrs1 .x5, h5_stk]; exact ha_i 7 (by decide))
  obtain ⟨s9, rs9, hps9, hw9, hf9, hrs9⟩ := step_sd_buf_ex (regions := regions) (i := 8) (fetch_of_slice hsl (k := 10) (hfl 10 (by decide)) hps8) hps8 hstk (by decide) (by rw [hrs8 .x5, hrs7 .x5, hrs6 .x5, hrs5 .x5, hrs4 .x5, hrs3 .x5, hrs2 .x5, hrs1 .x5, h5_stk]; exact ha_i 8 (by decide))
  obtain ⟨u1, ru1, hpu1, hmu1, h18_1, hru1⟩ := step_mv_ex (regions := regions) (fetch_of_slice hsl (k := 11) (hfl 11 (by decide)) hps9) hps9 (by decide)
  obtain ⟨u2, ru2, hpu2, hmu2, h19_2, hru2⟩ := step_mv_ex (regions := regions) (fetch_of_slice hsl (k := 12) (hfl 12 (by decide)) hpu1) hpu1 (by decide)
  obtain ⟨u3, ru3, hpu3, hmu3, h20_3, hru3⟩ := step_mv_ex (regions := regions) (fetch_of_slice hsl (k := 13) (hfl 13 (by decide)) hpu2) hpu2 (by decide)
  obtain ⟨u4, ru4, hpu4, hmu4, h21_4, hru4⟩ := step_mv_ex (regions := regions) (fetch_of_slice hsl (k := 14) (hfl 14 (by decide)) hpu3) hpu3 (by decide)
  obtain ⟨u5, ru5, hpu5, hmu5, h22_5, hru5⟩ := step_mv_ex (regions := regions) (fetch_of_slice hsl (k := 15) (hfl 15 (by decide)) hpu4) hpu4 (by decide)
  obtain ⟨u6, ru6, hpu6, hmu6, h23_6, hru6⟩ := step_mv_ex (regions := regions) (fetch_of_slice hsl (k := 16) (hfl 16 (by decide)) hpu5) hpu5 (by decide)
  have hmu_9 : u6.mem = s9.mem := hmu6.trans (hmu5.trans (hmu4.trans (hmu3.trans (hmu2.trans hmu1))))
  have hhr_s9 : ∀ r, r ≠ .x5 → s9.getReg r = s0.getReg r := fun r hr =>
    (hrs9 r).trans ((hrs8 r).trans ((hrs7 r).trans ((hrs6 r).trans ((hrs5 r).trans ((hrs4 r).trans ((hrs3 r).trans ((hrs2 r).trans ((hrs1 r).trans ((hr1 r hr).trans (hr0 r hr))))))))))
  have rtot := (((((((((((((((r0.thenDo r1).thenDo rs1).thenDo rs2).thenDo rs3).thenDo rs4).thenDo rs5).thenDo rs6).thenDo rs7).thenDo rs8).thenDo rs9).thenDo ru1).thenDo ru2).thenDo ru3).thenDo ru4).thenDo ru5).thenDo ru6
  refine ⟨u6, rtot, hpu6,
    fun a ha hn => by
      have : rdW u6 a = rdW s9 a := by unfold rdW MachineState.getMem; rw [hmu_9]
      rw [this, hf9 a ha (by unfold InRange at hn; omega), hf8 a ha (by unfold InRange at hn; omega),
          hf7 a ha (by unfold InRange at hn; omega), hf6 a ha (by unfold InRange at hn; omega),
          hf5 a ha (by unfold InRange at hn; omega), hf4 a ha (by unfold InRange at hn; omega),
          hf3 a ha (by unfold InRange at hn; omega), hf2 a ha (by unfold InRange at hn; omega),
          hf1 a ha (by unfold InRange at hn; omega)]
      unfold rdW MachineState.getMem; rw [hm1, hm0],
    by rw [hru6 .x18 (by decide), hru5 .x18 (by decide), hru4 .x18 (by decide), hru3 .x18 (by decide), hru2 .x18 (by decide), h18_1, hrs9 .x5, hrs8 .x5, hrs7 .x5, hrs6 .x5, hrs5 .x5, hrs4 .x5, hrs3 .x5, hrs2 .x5, hrs1 .x5, h5_stk],
    by rw [hru6 .x19 (by decide), hru5 .x19 (by decide), hru4 .x19 (by decide), hru3 .x19 (by decide), h19_2, hru1 .x10 (by decide), hhr_s9 .x10 (by decide), hx10],
    by rw [hru6 .x20 (by decide), hru5 .x20 (by decide), hru4 .x20 (by decide), h20_3, hru2 .x11 (by decide), hru1 .x11 (by decide), hhr_s9 .x11 (by decide), hx11],
    by rw [hru6 .x21 (by decide), hru5 .x21 (by decide), h21_4, hru3 .x12 (by decide), hru2 .x12 (by decide), hru1 .x12 (by decide), hhr_s9 .x12 (by decide), hx12],
    by rw [hru6 .x22 (by decide), h22_5, hru4 .x13 (by decide), hru3 .x13 (by decide), hru2 .x13 (by decide), hru1 .x13 (by decide), hhr_s9 .x13 (by decide), hx13],
    by rw [h23_6, hru5 .x14 (by decide), hru4 .x14 (by decide), hru3 .x14 (by decide), hru2 .x14 (by decide), hru1 .x14 (by decide), hhr_s9 .x14 (by decide), hx14],
    fun r hcs h1 h18 h19 h20 h21 h22 h23 h24 h25 =>
      (hru6 r h23).trans ((hru5 r h22).trans ((hru4 r h21).trans ((hru3 r h20).trans ((hru2 r h19).trans ((hru1 r h18).trans (hhr_s9 r (s8m_cs_ne hcs).1)))))),
    fun i hi => by
      have : rdW u6 (sb + OFF_S0_STK + off + 8 * i) = rdW s9 (sb + OFF_S0_STK + off + 8 * i) := by unfold rdW MachineState.getMem; rw [hmu_9]
      rw [this]
      match i, hi with
      | 0, _ => rw [hf9 _ (by unfold OFF_S0_STK; omega) (by omega), hf8 _ (by unfold OFF_S0_STK; omega) (by omega), hf7 _ (by unfold OFF_S0_STK; omega) (by omega), hf6 _ (by unfold OFF_S0_STK; omega) (by omega), hf5 _ (by unfold OFF_S0_STK; omega) (by omega), hf4 _ (by unfold OFF_S0_STK; omega) (by omega), hf3 _ (by unfold OFF_S0_STK; omega) (by omega), hf2 _ (by unfold OFF_S0_STK; omega) (by omega), hw1, hr1 .x1 (by decide), hr0 .x1 (by decide), hra]; rfl
      | 1, _ => rw [hf9 _ (by unfold OFF_S0_STK; omega) (by omega), hf8 _ (by unfold OFF_S0_STK; omega) (by omega), hf7 _ (by unfold OFF_S0_STK; omega) (by omega), hf6 _ (by unfold OFF_S0_STK; omega) (by omega), hf5 _ (by unfold OFF_S0_STK; omega) (by omega), hf4 _ (by unfold OFF_S0_STK; omega) (by omega), hf3 _ (by unfold OFF_S0_STK; omega) (by omega), hw2, hrs1 .x18, hr1 .x18 (by decide), hr0 .x18 (by decide)]; rfl
      | 2, _ => rw [hf9 _ (by unfold OFF_S0_STK; omega) (by omega), hf8 _ (by unfold OFF_S0_STK; omega) (by omega), hf7 _ (by unfold OFF_S0_STK; omega) (by omega), hf6 _ (by unfold OFF_S0_STK; omega) (by omega), hf5 _ (by unfold OFF_S0_STK; omega) (by omega), hf4 _ (by unfold OFF_S0_STK; omega) (by omega), hw3, hrs2 .x19, hrs1 .x19, hr1 .x19 (by decide), hr0 .x19 (by decide)]; rfl
      | 3, _ => rw [hf9 _ (by unfold OFF_S0_STK; omega) (by omega), hf8 _ (by unfold OFF_S0_STK; omega) (by omega), hf7 _ (by unfold OFF_S0_STK; omega) (by omega), hf6 _ (by unfold OFF_S0_STK; omega) (by omega), hf5 _ (by unfold OFF_S0_STK; omega) (by omega), hw4, hrs3 .x20, hrs2 .x20, hrs1 .x20, hr1 .x20 (by decide), hr0 .x20 (by decide)]; rfl
      | 4, _ => rw [hf9 _ (by unfold OFF_S0_STK; omega) (by omega), hf8 _ (by unfold OFF_S0_STK; omega) (by omega), hf7 _ (by unfold OFF_S0_STK; omega) (by omega), hf6 _ (by unfold OFF_S0_STK; omega) (by omega), hw5, hrs4 .x21, hrs3 .x21, hrs2 .x21, hrs1 .x21, hr1 .x21 (by decide), hr0 .x21 (by decide)]; rfl
      | 5, _ => rw [hf9 _ (by unfold OFF_S0_STK; omega) (by omega), hf8 _ (by unfold OFF_S0_STK; omega) (by omega), hf7 _ (by unfold OFF_S0_STK; omega) (by omega), hw6, hrs5 .x22, hrs4 .x22, hrs3 .x22, hrs2 .x22, hrs1 .x22, hr1 .x22 (by decide), hr0 .x22 (by decide)]; rfl
      | 6, _ => rw [hf9 _ (by unfold OFF_S0_STK; omega) (by omega), hf8 _ (by unfold OFF_S0_STK; omega) (by omega), hw7, hrs6 .x23, hrs5 .x23, hrs4 .x23, hrs3 .x23, hrs2 .x23, hrs1 .x23, hr1 .x23 (by decide), hr0 .x23 (by decide)]; rfl
      | 7, _ => rw [hf9 _ (by unfold OFF_S0_STK; omega) (by omega), hw8, hrs7 .x24, hrs6 .x24, hrs5 .x24, hrs4 .x24, hrs3 .x24, hrs2 .x24, hrs1 .x24, hr1 .x24 (by decide), hr0 .x24 (by decide)]; rfl
      | 8, _ => rw [hw9, hrs8 .x25, hrs7 .x25, hrs6 .x25, hrs5 .x25, hrs4 .x25, hrs3 .x25, hrs2 .x25, hrs1 .x25, hr1 .x25 (by decide), hr0 .x25 (by decide)]; rfl⟩

theorem s8Epi8_spec {regions : MemoryRegions} {image : Image}
    {base sb off ret : Nat} {s0 sE : State}
    (hsl : SliceAt image base (s8Epi8 off)) (mem : Step0Mem regions image sb)
    (hoff8 : off % 8 = 0) (hoff_hi : off + 72 ≤ 2048) (hret : 0x1000 + 4 * ret < 2 ^ 64)
    (hpc : sE.pc = pcAt base) (hx18 : sE.getReg .x18 = BitVec.ofNat 64 (sb + OFF_S0_STK))
    (hsave : ∀ i < 9, rdW sE (sb + OFF_S0_STK + off + 8 * i) =
      match i with | 0 => pcAt ret | 1 => s0.getReg .x18 | 2 => s0.getReg .x19
                   | 3 => s0.getReg .x20 | 4 => s0.getReg .x21 | 5 => s0.getReg .x22
                   | 6 => s0.getReg .x23 | 7 => s0.getReg .x24 | _ => s0.getReg .x25)
    (hcs_oth : ∀ r, IsCalleeSaved r → r ≠ .x1 → r ≠ .x18 → r ≠ .x19 → r ≠ .x20 → r ≠ .x21 →
      r ≠ .x22 → r ≠ .x23 → r ≠ .x24 → r ≠ .x25 → sE.getReg r = s0.getReg r)
    (hra : s0.getReg .x1 = pcAt ret) :
    ∃ sf : State, GuardedRuns regions image sE sf 10 10 ∧
      sf.pc = pcAt ret ∧ sf.mem = sE.mem ∧ (∀ r, IsCalleeSaved r → sf.getReg r = s0.getReg r) ∧
      sf.getReg .x10 = sE.getReg .x10 ∧ sf.getReg .x11 = sE.getReg .x11 ∧
      sf.getReg .x12 = sE.getReg .x12 ∧ sf.getReg .x13 = sE.getReg .x13 := by
  have hsb := mem.hsb_lt
  have hstk : BufOk regions image (sb + OFF_S0_STK + off) 9 false := by
    have h := (mem.sub_bufOk (byteOff := OFF_S0_STK + off) (words := 9)
      (by unfold OFF_S0_STK; omega) (by unfold OFF_S0_STK REGION_AB_BYTES; omega)).toRead
    rwa [← Nat.add_assoc] at h
  have hfl : ∀ t < 10, t < (s8Epi8 off).length := fun t ht => ht
  have ha_i : ∀ i < 9, BitVec.ofNat 64 (sb + OFF_S0_STK) + signExtend12 (BitVec.ofNat 12 (off + 8 * i)) =
      BitVec.ofNat 64 (sb + OFF_S0_STK + off + 8 * i) := fun i hi => by
    rw [s8m_sext12 (by omega), bv64_add]; congr 1; omega
  obtain ⟨e1, r1, hp1, hm1, hx1, hr1⟩ := step_ld_buf_ex (regions := regions) (i := 0) (fetch_of_slice hsl (k := 0) (hfl 0 (by decide)) hpc) hpc hstk (by decide) (by rw [hx18]; exact ha_i 0 (by decide)) (by decide)
  obtain ⟨e2, r2, hp2, hm2, hx25, hr2⟩ := step_ld_buf_ex (regions := regions) (i := 8) (fetch_of_slice hsl (k := 1) (hfl 1 (by decide)) hp1) hp1 hstk (by decide) (by rw [hr1 .x18 (by decide), hx18]; exact ha_i 8 (by decide)) (by decide)
  obtain ⟨e3, r3, hp3, hm3, hx24, hr3⟩ := step_ld_buf_ex (regions := regions) (i := 7) (fetch_of_slice hsl (k := 2) (hfl 2 (by decide)) hp2) hp2 hstk (by decide) (by rw [hr2 .x18 (by decide), hr1 .x18 (by decide), hx18]; exact ha_i 7 (by decide)) (by decide)
  obtain ⟨e4, r4, hp4, hm4, hx23, hr4⟩ := step_ld_buf_ex (regions := regions) (i := 6) (fetch_of_slice hsl (k := 3) (hfl 3 (by decide)) hp3) hp3 hstk (by decide) (by rw [hr3 .x18 (by decide), hr2 .x18 (by decide), hr1 .x18 (by decide), hx18]; exact ha_i 6 (by decide)) (by decide)
  obtain ⟨e5, r5, hp5, hm5, hx22, hr5⟩ := step_ld_buf_ex (regions := regions) (i := 5) (fetch_of_slice hsl (k := 4) (hfl 4 (by decide)) hp4) hp4 hstk (by decide) (by rw [hr4 .x18 (by decide), hr3 .x18 (by decide), hr2 .x18 (by decide), hr1 .x18 (by decide), hx18]; exact ha_i 5 (by decide)) (by decide)
  obtain ⟨e6, r6, hp6, hm6, hx21, hr6⟩ := step_ld_buf_ex (regions := regions) (i := 4) (fetch_of_slice hsl (k := 5) (hfl 5 (by decide)) hp5) hp5 hstk (by decide) (by rw [hr5 .x18 (by decide), hr4 .x18 (by decide), hr3 .x18 (by decide), hr2 .x18 (by decide), hr1 .x18 (by decide), hx18]; exact ha_i 4 (by decide)) (by decide)
  obtain ⟨e7, r7, hp7, hm7, hx20, hr7⟩ := step_ld_buf_ex (regions := regions) (i := 3) (fetch_of_slice hsl (k := 6) (hfl 6 (by decide)) hp6) hp6 hstk (by decide) (by rw [hr6 .x18 (by decide), hr5 .x18 (by decide), hr4 .x18 (by decide), hr3 .x18 (by decide), hr2 .x18 (by decide), hr1 .x18 (by decide), hx18]; exact ha_i 3 (by decide)) (by decide)
  obtain ⟨e8, r8, hp8, hm8, hx19, hr8⟩ := step_ld_buf_ex (regions := regions) (i := 2) (fetch_of_slice hsl (k := 7) (hfl 7 (by decide)) hp7) hp7 hstk (by decide) (by rw [hr7 .x18 (by decide), hr6 .x18 (by decide), hr5 .x18 (by decide), hr4 .x18 (by decide), hr3 .x18 (by decide), hr2 .x18 (by decide), hr1 .x18 (by decide), hx18]; exact ha_i 2 (by decide)) (by decide)
  obtain ⟨e9, r9, hp9, hm9, hx18', hr9⟩ := step_ld_buf_ex (regions := regions) (i := 1) (fetch_of_slice hsl (k := 8) (hfl 8 (by decide)) hp8) hp8 hstk (by decide) (by rw [hr8 .x18 (by decide), hr7 .x18 (by decide), hr6 .x18 (by decide), hr5 .x18 (by decide), hr4 .x18 (by decide), hr3 .x18 (by decide), hr2 .x18 (by decide), hr1 .x18 (by decide), hx18]; exact ha_i 1 (by decide)) (by decide)
  have hx1_e9 : e9.getReg .x1 = pcAt ret := by
    rw [hr9 .x1 (by decide), hr8 .x1 (by decide), hr7 .x1 (by decide), hr6 .x1 (by decide), hr5 .x1 (by decide), hr4 .x1 (by decide), hr3 .x1 (by decide), hr2 .x1 (by decide), hx1, hsave 0 (by decide)]; rfl
  obtain ⟨sf, rf, hpf, hmf, hrf⟩ := step_ret_ex (regions := regions) (fetch_of_slice hsl (k := 9) (hfl 9 (by decide)) hp9) hp9 hx1_e9 hret
  have hkeep : ∀ r, r ≠ .x1 → r ≠ .x18 → r ≠ .x19 → r ≠ .x20 → r ≠ .x21 → r ≠ .x22 → r ≠ .x23 → r ≠ .x24 → r ≠ .x25 →
      sf.getReg r = sE.getReg r := fun r h1 h18 h19 h20 h21 h22 h23 h24 h25 =>
    (hrf r).trans ((hr9 r h18).trans ((hr8 r h19).trans ((hr7 r h20).trans ((hr6 r h21).trans ((hr5 r h22).trans ((hr4 r h23).trans ((hr3 r h24).trans ((hr2 r h25).trans (hr1 r h1)))))))))
  refine ⟨sf, ((((((((r1.thenDo r2).thenDo r3).thenDo r4).thenDo r5).thenDo r6).thenDo r7).thenDo r8).thenDo r9).thenDo rf,
    hpf, hmf.trans (hm9.trans (hm8.trans (hm7.trans (hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1)))))))),
    fun r hr => ?_,
    hkeep .x10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    hkeep .x11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    hkeep .x12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    hkeep .x13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)⟩
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [hrf .x1, hx1_e9, hra]
  · exact (hkeep .x8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans (hcs_oth .x8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  · exact (hkeep .x9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans (hcs_oth .x9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  · rw [hrf .x18, hx18']; have : ∀ a, rdW e8 a = rdW sE a := fun a => by unfold rdW MachineState.getMem; rw [hm8, hm7, hm6, hm5, hm4, hm3, hm2, hm1]
    rw [this, hsave 1 (by decide)]; rfl
  · rw [hrf .x19, hr9 .x19 (by decide), hx19]; have : ∀ a, rdW e7 a = rdW sE a := fun a => by unfold rdW MachineState.getMem; rw [hm7, hm6, hm5, hm4, hm3, hm2, hm1]
    rw [this, hsave 2 (by decide)]; rfl
  · rw [hrf .x20, hr9 .x20 (by decide), hr8 .x20 (by decide), hx20]; have : ∀ a, rdW e6 a = rdW sE a := fun a => by unfold rdW MachineState.getMem; rw [hm6, hm5, hm4, hm3, hm2, hm1]
    rw [this, hsave 3 (by decide)]; rfl
  · rw [hrf .x21, hr9 .x21 (by decide), hr8 .x21 (by decide), hr7 .x21 (by decide), hx21]; have : ∀ a, rdW e5 a = rdW sE a := fun a => by unfold rdW MachineState.getMem; rw [hm5, hm4, hm3, hm2, hm1]
    rw [this, hsave 4 (by decide)]; rfl
  · rw [hrf .x22, hr9 .x22 (by decide), hr8 .x22 (by decide), hr7 .x22 (by decide), hr6 .x22 (by decide), hx22]; have : ∀ a, rdW e4 a = rdW sE a := fun a => by unfold rdW MachineState.getMem; rw [hm4, hm3, hm2, hm1]
    rw [this, hsave 5 (by decide)]; rfl
  · rw [hrf .x23, hr9 .x23 (by decide), hr8 .x23 (by decide), hr7 .x23 (by decide), hr6 .x23 (by decide), hr5 .x23 (by decide), hx23]; have : ∀ a, rdW e3 a = rdW sE a := fun a => by unfold rdW MachineState.getMem; rw [hm3, hm2, hm1]
    rw [this, hsave 6 (by decide)]; rfl
  · rw [hrf .x24, hr9 .x24 (by decide), hr8 .x24 (by decide), hr7 .x24 (by decide), hr6 .x24 (by decide), hr5 .x24 (by decide), hr4 .x24 (by decide), hx24]; have : ∀ a, rdW e2 a = rdW sE a := fun a => by unfold rdW MachineState.getMem; rw [hm2, hm1]
    rw [this, hsave 7 (by decide)]; rfl
  · rw [hrf .x25, hr9 .x25 (by decide), hr8 .x25 (by decide), hr7 .x25 (by decide), hr6 .x25 (by decide), hr5 .x25 (by decide), hr4 .x25 (by decide), hr3 .x25 (by decide), hx25]; have : ∀ a, rdW e1 a = rdW sE a := fun a => by unfold rdW MachineState.getMem; rw [hm1]
    rw [this, hsave 8 (by decide)]; rfl
  · exact (hkeep .x26 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans (hcs_oth .x26 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  · exact (hkeep .x27 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans (hcs_oth .x27 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))

-- =====================================================================
-- Section 2: `S8TopBases`, Call Helpers & `fpUVec28PrimalCode` (72 instrs)
-- =====================================================================

/-- Code-base bundle for `fpUVec28PrimalCode`. -/
structure S8UVec28Bases where
  U         : S8TopBases
  bS8Prim28 : Nat
  bS8Dual28 : Nat

structure S8UVec28Bases.SlicesOk (T : S8UVec28Bases) (image : Image) : Prop where
  hU        : T.U.SlicesOk image
  hS8Prim28 : SliceAt image T.bS8Prim28 (fpS8Primal28Code T.bS8Prim28 T.U)
  hS8Dual28 : SliceAt image T.bS8Dual28 (fpS8Dual28Code T.bS8Dual28 T.U)
  hbS8Prim  : T.bS8Prim28 + 92 < 2 ^ 17
  hbS8Dual  : T.bS8Dual28 + 97 < 2 ^ 17

/-- Parameterized call helper: `[MV x10 x19, MV x11 x20, ADD x12 x21 ri, LI x13 imm, JAL target]`. -/
theorem s8_exec_call4_add_li_r {regions : MemoryRegions} {image : Image}
    {base target sb offStk cy : Nat} {ri : Reg} {imm : BitVec 12} {P Q : State → Prop} {s0 : State}
    (hsl : SliceAt image base
      [ .base (.ADDI .x10 .x19 (0 : BitVec 12)), .base (.ADDI .x11 .x20 (0 : BitVec 12))
      , .base (.ADD .x12 .x21 ri), .base (.ADDI .x13 .x0 imm)
      , .base (.JAL .x1 (relJalOff (base + 4) target)) ])
    (hba : base + 5 < 2 ^ 17) (htgt : target < 2 ^ 17)
    (hri : ri ≠ .x10 ∧ ri ≠ .x11)
    (hP_mem : ∀ s1 s2, s1.mem = s2.mem → P s1 → P s2)
    (hcall : CallStep regions image sb target offStk cy P Q
      (fun s => s.getReg .x10 = s0.getReg .x19 ∧ s.getReg .x11 = s0.getReg .x20 ∧
        s.getReg .x12 = s0.getReg .x21 + s0.getReg ri ∧ s.getReg .x13 = signExtend12 imm))
    (hpc : s0.pc = pcAt base) (hP : P s0) :
    ∃ sf : State, GuardedRunsLe regions image s0 sf (cy + 5) (cy + 5) ∧
      sf.pc = pcAt (base + 5) ∧
      MemExcept s0 sf (S8WorkMod sb offStk) ∧
      (∀ r, IsCalleeSaved r → r ≠ .x1 → sf.getReg r = s0.getReg r) ∧
      Q sf := by
  have hfl : ∀ t < 5, t < ([ .base (.ADDI .x10 .x19 (0 : BitVec 12)), .base (.ADDI .x11 .x20 (0 : BitVec 12))
      , .base (.ADD .x12 .x21 ri), .base (.ADDI .x13 .x0 imm)
      , .base (.JAL .x1 (relJalOff (base + 4) target)) ] : List Instruction).length := fun _ h => h
  obtain ⟨s1, r1, hp1, hm1, hx10, hr1⟩ := step_mv_ex (regions := regions) (fetch_of_slice hsl (k := 0) (hfl 0 (by decide)) hpc) hpc (by decide)
  obtain ⟨s2, r2, hp2, hm2, hx11, hr2⟩ := step_mv_ex (regions := regions) (fetch_of_slice hsl (k := 1) (hfl 1 (by decide)) hp1) hp1 (by decide)
  obtain ⟨s3, r3, hp3, hm3, hx12, hr3⟩ := step_add_ex (regions := regions) (fetch_of_slice hsl (k := 2) (hfl 2 (by decide)) hp2) hp2 (by decide)
  obtain ⟨s4, r4, hp4, hm4, hx13, hr4⟩ := step_li12_ex (regions := regions) (fetch_of_slice hsl (k := 3) (hfl 3 (by decide)) hp3) hp3 (by decide)
  obtain ⟨s5, r5, hp5, hm5, hx1, hr5⟩ := step_jal_ex (regions := regions) (fetch_of_slice hsl (k := 4) (hfl 4 (by decide)) hp4) hp4
    (pcAt_jl_small (by omega) (by omega)) (by decide)
  have hm5_0 : s5.mem = s0.mem := hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1)))
  have hcs5 : ∀ r, IsCalleeSaved r → r ≠ .x1 → s5.getReg r = s0.getReg r := fun r hr h1 =>
    (hr5 r h1).trans ((hr4 r (s8m_cs_ne hr).2.2.2.2.1).trans ((hr3 r (s8m_cs_ne hr).2.2.2.1).trans
      ((hr2 r (s8m_cs_ne hr).2.2.1).trans (hr1 r (s8m_cs_ne hr).2.1))))
  obtain ⟨sf, rf, hpf, hmf, hcsf, hQf⟩ := hcall.run s5 (base + 5) (ret_lt_pow64_of_small (by omega)) hp5 hx1
    ⟨by rw [hr5 .x10 (by decide), hr4 .x10 (by decide), hr3 .x10 (by decide), hr2 .x10 (by decide), hx10],
     by rw [hr5 .x11 (by decide), hr4 .x11 (by decide), hr3 .x11 (by decide), hx11, hr1 .x20 (by decide)],
     by rw [hr5 .x12 (by decide), hr4 .x12 (by decide), hx12, hr2 .x21 (by decide), hr1 .x21 (by decide), hr2 ri hri.2, hr1 ri hri.1],
     by rw [hr5 .x13 (by decide), hx13]⟩
    (hP_mem s0 s5 hm5_0.symm hP)
  refine ⟨sf, ((GuardedRunsLe.of_exact ((((r1.thenDo r2).thenDo r3).thenDo r4).thenDo r5)).thenDo rf).mono (by omega) (by omega), hpf,
    fun a ha hn => by rw [hmf.rdW_eq ha hn]; unfold rdW MachineState.getMem; rw [hm5_0],
    fun r hr h1 => (hcsf r hr).trans (hcs5 r hr h1), hQf⟩

/-- Parameterized call helper: `[MV x10 x19, MV x11 x20, ADD x12 x21 ri, ADDI x13 x12 1, JAL target]`. -/
theorem s8_exec_call4_add_inc_r {regions : MemoryRegions} {image : Image}
    {base target sb offStk cy : Nat} {ri : Reg} {P Q : State → Prop} {s0 : State}
    (hsl : SliceAt image base
      [ .base (.ADDI .x10 .x19 (0 : BitVec 12)), .base (.ADDI .x11 .x20 (0 : BitVec 12))
      , .base (.ADD .x12 .x21 ri), .base (.ADDI .x13 .x12 (1 : BitVec 12))
      , .base (.JAL .x1 (relJalOff (base + 4) target)) ])
    (hba : base + 5 < 2 ^ 17) (htgt : target < 2 ^ 17)
    (hri : ri ≠ .x10 ∧ ri ≠ .x11)
    (hP_mem : ∀ s1 s2, s1.mem = s2.mem → P s1 → P s2)
    (hcall : CallStep regions image sb target offStk cy P Q
      (fun s => s.getReg .x10 = s0.getReg .x19 ∧ s.getReg .x11 = s0.getReg .x20 ∧
        s.getReg .x12 = s0.getReg .x21 + s0.getReg ri ∧
        s.getReg .x13 = s0.getReg .x21 + s0.getReg ri + signExtend12 (1 : BitVec 12)))
    (hpc : s0.pc = pcAt base) (hP : P s0) :
    ∃ sf : State, GuardedRunsLe regions image s0 sf (cy + 5) (cy + 5) ∧
      sf.pc = pcAt (base + 5) ∧
      MemExcept s0 sf (S8WorkMod sb offStk) ∧
      (∀ r, IsCalleeSaved r → r ≠ .x1 → sf.getReg r = s0.getReg r) ∧
      Q sf := by
  have hfl : ∀ t < 5, t < ([ .base (.ADDI .x10 .x19 (0 : BitVec 12)), .base (.ADDI .x11 .x20 (0 : BitVec 12))
      , .base (.ADD .x12 .x21 ri), .base (.ADDI .x13 .x12 (1 : BitVec 12))
      , .base (.JAL .x1 (relJalOff (base + 4) target)) ] : List Instruction).length := fun _ h => h
  obtain ⟨s1, r1, hp1, hm1, hx10, hr1⟩ := step_mv_ex (regions := regions) (fetch_of_slice hsl (k := 0) (hfl 0 (by decide)) hpc) hpc (by decide)
  obtain ⟨s2, r2, hp2, hm2, hx11, hr2⟩ := step_mv_ex (regions := regions) (fetch_of_slice hsl (k := 1) (hfl 1 (by decide)) hp1) hp1 (by decide)
  obtain ⟨s3, r3, hp3, hm3, hx12, hr3⟩ := step_add_ex (regions := regions) (fetch_of_slice hsl (k := 2) (hfl 2 (by decide)) hp2) hp2 (by decide)
  obtain ⟨s4, r4, hp4, hm4, hx13, hr4⟩ := step_addi_ex (regions := regions) (fetch_of_slice hsl (k := 3) (hfl 3 (by decide)) hp3) hp3 (by decide)
  obtain ⟨s5, r5, hp5, hm5, hx1, hr5⟩ := step_jal_ex (regions := regions) (fetch_of_slice hsl (k := 4) (hfl 4 (by decide)) hp4) hp4
    (pcAt_jl_small (by omega) (by omega)) (by decide)
  have hm5_0 : s5.mem = s0.mem := hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1)))
  have hcs5 : ∀ r, IsCalleeSaved r → r ≠ .x1 → s5.getReg r = s0.getReg r := fun r hr h1 =>
    (hr5 r h1).trans ((hr4 r (s8m_cs_ne hr).2.2.2.2.1).trans ((hr3 r (s8m_cs_ne hr).2.2.2.1).trans
      ((hr2 r (s8m_cs_ne hr).2.2.1).trans (hr1 r (s8m_cs_ne hr).2.1))))
  obtain ⟨sf, rf, hpf, hmf, hcsf, hQf⟩ := hcall.run s5 (base + 5) (ret_lt_pow64_of_small (by omega)) hp5 hx1
    ⟨by rw [hr5 .x10 (by decide), hr4 .x10 (by decide), hr3 .x10 (by decide), hr2 .x10 (by decide), hx10],
     by rw [hr5 .x11 (by decide), hr4 .x11 (by decide), hr3 .x11 (by decide), hx11, hr1 .x20 (by decide)],
     by rw [hr5 .x12 (by decide), hr4 .x12 (by decide), hx12, hr2 .x21 (by decide), hr1 .x21 (by decide), hr2 ri hri.2, hr1 ri hri.1],
     by rw [hr5 .x13 (by decide), hx13, hx12, hr2 .x21 (by decide), hr1 .x21 (by decide), hr2 ri hri.2, hr1 ri hri.1]⟩
    (hP_mem s0 s5 hm5_0.symm hP)
  refine ⟨sf, ((GuardedRunsLe.of_exact ((((r1.thenDo r2).thenDo r3).thenDo r4).thenDo r5)).thenDo rf).mono (by omega) (by omega), hpf,
    fun a ha hn => by rw [hmf.rdW_eq ha hn]; unfold rdW MachineState.getMem; rw [hm5_0],
    fun r hr h1 => (hcsf r hr).trans (hcs5 r hr h1), hQf⟩

/-- Relocatable `UVec-DBKZ(28, tours)` Primal driver (`86` instrs, save frame `[512..584)`).
Args: `x10 = sb`, `x11 = k`, `x12 = a`, `x13 = n` (`29 ≤ n ≤ 65`), `x14 = tours` (`1 ≤ tours ≤ 4`),
`x1 = pcAt ret`. Preserves ALL `IsCalleeSaved`. -/
def fpUVec28PrimalCode (myBase : Nat) (T : S8UVec28Bases) : List Instruction :=
  s8Pro8 512 ++
  -- 0. Initial fpLLLRange(sb, k, a, a + n, 0, 0) [17..23]
  [ .base (.ADDI .x10 .x19 (0 : BitVec 12))                        -- 17
  , .base (.ADDI .x11 .x20 (0 : BitVec 12))                        -- 18
  , .base (.ADDI .x12 .x21 (0 : BitVec 12))                        -- 19
  , .base (.ADD  .x13 .x21 .x22)                                   -- 20: a + n
  , .base (.ADDI .x14 .x0  (0 : BitVec 12))                        -- 21
  , .base (.ADDI .x15 .x0  (0 : BitVec 12))                        -- 22
  , .base (.JAL  .x1  (relJalOff (myBase + 23) T.U.M.bLLL))        -- 23
  -- Outer tour loop: t = 0 .. tours - 1 [24..65]
  , .base (.ADDI .x24 .x0  (0 : BitVec 12))                        -- 24: t = 0
  , .base (.BGEU .x24 .x23 (relBranchOff 25 66))                   -- 25: if t >= tours goto 66
  -- Forward sweep: i = 0 .. n - 28 [26..47]
  , .base (.ADDI .x25 .x0  (0 : BitVec 12))                        -- 26: i = 0
  , .base (.ADDI .x5  .x22 (BitVec.ofInt 12 (-27)))                -- 27: n - 27
  , .base (.BGEU .x25 .x5  (relBranchOff 28 48))                   -- 28: if i >= n - 27 goto 48
  , .base (.ADDI .x10 .x19 (0 : BitVec 12))                        -- 29
  , .base (.ADDI .x11 .x20 (0 : BitVec 12))                        -- 30
  , .base (.ADD  .x12 .x21 .x25)                                   -- 31: a + i
  , .base (.ADDI .x13 .x0  (28 : BitVec 12))                       -- 32: 28
  , .base (.JAL  .x1  (relJalOff (myBase + 33) T.bS8Prim28))       -- 33: fpS8Primal28(a+i, 28)
  , .base (.ADDI .x10 .x19 (0 : BitVec 12))                        -- 34
  , .base (.ADDI .x11 .x20 (0 : BitVec 12))                        -- 35
  , .base (.ADD  .x12 .x21 .x25)                                   -- 36: a + i
  , .base (.ADDI .x13 .x12 (1 : BitVec 12))                        -- 37: a + i + 1
  , .base (.JAL  .x1  (relJalOff (myBase + 38) T.U.M.bSizeRedRng)) -- 38: fpSizeRedRng(a+i, a+i+1)
  , .base (.ADDI .x10 .x19 (0 : BitVec 12))                        -- 39
  , .base (.ADDI .x11 .x20 (0 : BitVec 12))                        -- 40
  , .base (.ADDI .x12 .x21 (0 : BitVec 12))                        -- 41: a
  , .base (.ADD  .x13 .x21 .x22)                                   -- 42: a + n
  , .base (.ADDI .x14 .x0  (0 : BitVec 12))                        -- 43
  , .base (.ADDI .x15 .x0  (0 : BitVec 12))                        -- 44
  , .base (.JAL  .x1  (relJalOff (myBase + 45) T.U.M.bLLL))        -- 45: fpLLLRange(a, a+n)
  , .base (.ADDI .x25 .x25 (1 : BitVec 12))                        -- 46: i += 1
  , .base (.JAL  .x0  (relJalOff 47 27))                           -- 47: goto 27
  -- Backward sweep: i = n - 28 down to 0 [48..63]
  , .base (.ADDI .x25 .x22 (BitVec.ofInt 12 (-28)))                -- 48: i = n - 28
  , .base (.ADDI .x10 .x19 (0 : BitVec 12))                        -- 49
  , .base (.ADDI .x11 .x20 (0 : BitVec 12))                        -- 50
  , .base (.ADD  .x12 .x21 .x25)                                   -- 51: a + i
  , .base (.ADDI .x13 .x0  (28 : BitVec 12))                       -- 52: 28
  , .base (.JAL  .x1  (relJalOff (myBase + 53) T.bS8Dual28))       -- 53: fpS8Dual28(a+i, 28)
  , .base (.ADDI .x10 .x19 (0 : BitVec 12))                        -- 54
  , .base (.ADDI .x11 .x20 (0 : BitVec 12))                        -- 55
  , .base (.ADDI .x12 .x21 (0 : BitVec 12))                        -- 56: a
  , .base (.ADD  .x13 .x21 .x22)                                   -- 57: a + n
  , .base (.ADDI .x14 .x0  (0 : BitVec 12))                        -- 58
  , .base (.ADDI .x15 .x0  (0 : BitVec 12))                        -- 59
  , .base (.JAL  .x1  (relJalOff (myBase + 60) T.U.M.bLLL))        -- 60: fpLLLRange(a, a+n)
  , .base (.BEQ  .x25 .x0  (relBranchOff 61 64))                   -- 61: if i == 0 goto 64
  , .base (.ADDI .x25 .x25 (BitVec.ofInt 12 (-1)))                 -- 62: i -= 1
  , .base (.JAL  .x0  (relJalOff 63 49))                           -- 63: goto 49
  , .base (.ADDI .x24 .x24 (1 : BitVec 12))                        -- 64: t += 1
  , .base (.JAL  .x0  (relJalOff 65 25))                           -- 65: goto 25
  -- Final fpS8Primal28(a, 28) + fpSizeRedRng(a, a + 1) [66..75]
  , .base (.ADDI .x10 .x19 (0 : BitVec 12))                        -- 66
  , .base (.ADDI .x11 .x20 (0 : BitVec 12))                        -- 67
  , .base (.ADDI .x12 .x21 (0 : BitVec 12))                        -- 68
  , .base (.ADDI .x13 .x0  (28 : BitVec 12))                       -- 69
  , .base (.JAL  .x1  (relJalOff (myBase + 70) T.bS8Prim28))       -- 70
  , .base (.ADDI .x10 .x19 (0 : BitVec 12))                        -- 71
  , .base (.ADDI .x11 .x20 (0 : BitVec 12))                        -- 72
  , .base (.ADDI .x12 .x21 (0 : BitVec 12))                        -- 73
  , .base (.ADDI .x13 .x21 (1 : BitVec 12))                        -- 74: a + 1
  , .base (.JAL  .x1  (relJalOff (myBase + 75) T.U.M.bSizeRedRng)) -- 75
  ] ++ s8Epi8 512

theorem fpUVec28PrimalCode_length (myBase : Nat) (T : S8UVec28Bases) :
    (fpUVec28PrimalCode myBase T).length = 86 := rfl

/-- Compositional call contract for `fpUVec28PrimalCode` (`29 ≤ n ≤ 65`, `tours` tours). -/
structure UVec28PrimalCalls (regions : MemoryRegions) (image : Image) (T : S8UVec28Bases)
    (sb k a n tours : Nat) (P Q : State → Prop) (cyTot : Nat) : Type where
  TourInv  : Nat → State → Prop
  FwdInv   : Nat → Nat → State → Prop
  BwdInv   : Nat → Nat → State → Prop
  MidF     : Nat → Nat → State → Prop
  MidF2    : Nat → Nat → State → Prop
  MidB     : Nat → Nat → State → Prop
  FinMid   : State → Prop
  cyLLL    : Nat
  cyP28    : Nat
  cyD28    : Nat
  cySR     : Nat
  hP_mem   : ∀ s1 s2, s1.mem = s2.mem → P s1 → P s2
  hP_stk   : ∀ s1 s2, MemExcept s1 s2 (fun a => InRange a (sb + OFF_S0_STK + 512) (sb + OFF_S0_STK + 584)) → P s1 → P s2
  hT_mem   : ∀ t s1 s2, s1.mem = s2.mem → TourInv t s1 → TourInv t s2
  hF_mem   : ∀ t i s1 s2, s1.mem = s2.mem → FwdInv t i s1 → FwdInv t i s2
  hB_mem   : ∀ t d s1 s2, s1.mem = s2.mem → BwdInv t d s1 → BwdInv t d s2
  hQ_mem   : ∀ s1 s2, s1.mem = s2.mem → Q s1 → Q s2
  initLLL  : CallStep regions image sb T.U.M.bLLL 512 cyLLL P (TourInv 0)
    (fun s => s.getReg .x10 = BitVec.ofNat 64 sb ∧ s.getReg .x11 = BitVec.ofNat 64 k ∧
      s.getReg .x12 = BitVec.ofNat 64 a ∧ s.getReg .x13 = BitVec.ofNat 64 (a + n) ∧
      s.getReg .x14 = 0#64 ∧ s.getReg .x15 = 0#64)
  fwdStart : ∀ t < tours, ∀ s, TourInv t s → FwdInv t 0 s
  fwdP28   : ∀ t < tours, ∀ i ≤ n - 28, CallStep regions image sb T.bS8Prim28 512 cyP28 (FwdInv t i) (MidF t i)
    (fun s => s.getReg .x10 = BitVec.ofNat 64 sb ∧ s.getReg .x11 = BitVec.ofNat 64 k ∧
      s.getReg .x12 = BitVec.ofNat 64 (a + i) ∧ s.getReg .x13 = 28#64)
  fwdSR    : ∀ t < tours, ∀ i ≤ n - 28, CallStep regions image sb T.U.M.bSizeRedRng 512 cySR (MidF t i) (MidF2 t i)
    (fun s => s.getReg .x10 = BitVec.ofNat 64 sb ∧ s.getReg .x11 = BitVec.ofNat 64 k ∧
      s.getReg .x12 = BitVec.ofNat 64 (a + i) ∧ s.getReg .x13 = BitVec.ofNat 64 (a + i + 1))
  fwdLLL   : ∀ t < tours, ∀ i ≤ n - 28, CallStep regions image sb T.U.M.bLLL 512 cyLLL (MidF2 t i) (FwdInv t (i + 1))
    (fun s => s.getReg .x10 = BitVec.ofNat 64 sb ∧ s.getReg .x11 = BitVec.ofNat 64 k ∧
      s.getReg .x12 = BitVec.ofNat 64 a ∧ s.getReg .x13 = BitVec.ofNat 64 (a + n) ∧
      s.getReg .x14 = 0#64 ∧ s.getReg .x15 = 0#64)
  bwdStart : ∀ t < tours, ∀ s, FwdInv t (n - 27) s → BwdInv t 0 s
  bwdD28   : ∀ t < tours, ∀ d ≤ n - 28, CallStep regions image sb T.bS8Dual28 512 cyD28 (BwdInv t d) (MidB t d)
    (fun s => s.getReg .x10 = BitVec.ofNat 64 sb ∧ s.getReg .x11 = BitVec.ofNat 64 k ∧
      s.getReg .x12 = BitVec.ofNat 64 (a + (n - 28 - d)) ∧ s.getReg .x13 = 28#64)
  bwdLLL   : ∀ t < tours, ∀ d ≤ n - 28, CallStep regions image sb T.U.M.bLLL 512 cyLLL (MidB t d) (BwdInv t (d + 1))
    (fun s => s.getReg .x10 = BitVec.ofNat 64 sb ∧ s.getReg .x11 = BitVec.ofNat 64 k ∧
      s.getReg .x12 = BitVec.ofNat 64 a ∧ s.getReg .x13 = BitVec.ofNat 64 (a + n) ∧
      s.getReg .x14 = 0#64 ∧ s.getReg .x15 = 0#64)
  bwdEnd   : ∀ t < tours, ∀ s, BwdInv t (n - 27) s → TourInv (t + 1) s
  finP28   : CallStep regions image sb T.bS8Prim28 512 cyP28 (TourInv tours) FinMid
    (fun s => s.getReg .x10 = BitVec.ofNat 64 sb ∧ s.getReg .x11 = BitVec.ofNat 64 k ∧
      s.getReg .x12 = BitVec.ofNat 64 a ∧ s.getReg .x13 = 28#64)
  finSR    : CallStep regions image sb T.U.M.bSizeRedRng 512 cySR FinMid Q
    (fun s => s.getReg .x10 = BitVec.ofNat 64 sb ∧ s.getReg .x11 = BitVec.ofNat 64 k ∧
      s.getReg .x12 = BitVec.ofNat 64 a ∧ s.getReg .x13 = BitVec.ofNat 64 (a + 1))
  hcy      : 60 + cyLLL + tours * ((n - 27) * (cyP28 + cySR + cyD28 + 2 * cyLLL + 45) + 20) + cyP28 + cySR ≤ cyTot

private theorem u28_sub_const {x c : Nat} (hc : c ≤ x) (hc12 : c ≤ 2048) (hx : x < 2 ^ 64) :
    BitVec.ofNat 64 x + signExtend12 (BitVec.ofInt 12 (-(c : Int))) = BitVec.ofNat 64 (x - c) := by
  have hse : signExtend12 (BitVec.ofInt 12 (-(c : Int))) = BitVec.ofNat 64 (2 ^ 64 - c) := by
    by_cases hc0 : c = 0
    · subst hc0; decide
    · unfold signExtend12; apply BitVec.eq_of_toInt_eq
      rw [BitVec.toInt_signExtend, show min 64 12 = 12 by decide,
          BitVec.toInt_ofInt, Int.bmod_bmod_of_dvd (dvd_refl _),
          BitVec.toInt_eq_toNat_cond, bv64_toNat_eq (by omega), ite_eq_right (by omega)]
      unfold Int.bmod
      change (if (-(c : Int)) % ((2 ^ 12 : Nat) : Int) < (((2 ^ 12 : Nat) : Int) + 1) / 2
              then (-(c : Int)) % ((2 ^ 12 : Nat) : Int)
              else (-(c : Int)) % ((2 ^ 12 : Nat) : Int) - ((2 ^ 12 : Nat) : Int)) = _
      split_ifs <;> omega
  rw [hse, bv64_add]; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat]
  have : x + (2 ^ 64 - c) = (x - c) + 2 ^ 64 := by omega
  rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

/-- **Verified Specification of `fpUVec28PrimalCode` (`86` instrs):** -/
theorem fpUVec28Primal_spec {regions : MemoryRegions} {image : Image}
    {myBase sb k a n tours ret cyTot : Nat} {T : S8UVec28Bases} {P Q : State → Prop} {s0 : State}
    (hslice : SliceAt image myBase (fpUVec28PrimalCode myBase T))
    (hT : T.SlicesOk image) (hmy : myBase + 86 < 2 ^ 17)
    (mem : Step0Mem regions image sb)
    (hn29 : 29 ≤ n) (han : a + n ≤ k) (hk65 : k ≤ 65) (htours : tours ≤ 65)
    (hret : 0x1000 + 4 * ret < 2 ^ 64)
    (C : UVec28PrimalCalls regions image T sb k a n tours P Q cyTot)
    (hpc : s0.pc = pcAt myBase) (hra : s0.getReg .x1 = pcAt ret)
    (hx10 : s0.getReg .x10 = BitVec.ofNat 64 sb) (hx11 : s0.getReg .x11 = BitVec.ofNat 64 k)
    (hx12 : s0.getReg .x12 = BitVec.ofNat 64 a) (hx13 : s0.getReg .x13 = BitVec.ofNat 64 n)
    (hx14 : s0.getReg .x14 = BitVec.ofNat 64 tours) (hP : P s0) :
    ∃ sf : State, GuardedRunsLe regions image s0 sf cyTot cyTot ∧
      sf.pc = pcAt ret ∧
      MemExcept s0 sf (S8WorkMod sb 584) ∧
      (∀ r, IsCalleeSaved r → sf.getReg r = s0.getReg r) ∧
      Q sf := by
  have hsb := mem.hsb_lt
  have hfl : ∀ t < 86, t < (fpUVec28PrimalCode myBase T).length := fun t ht => by rw [fpUVec28PrimalCode_length]; exact ht
  have hsl_pro : SliceAt image myBase (s8Pro8 512) := hslice.of_subslice_eq (off := 0) (by rw [fpUVec28PrimalCode_length]; decide) rfl
  have hsl_epi : SliceAt image (myBase + 76) (s8Epi8 512) := hslice.of_subslice_eq (off := 76) (by rw [fpUVec28PrimalCode_length]; decide) rfl
  have hsl_lll : SliceAt image (myBase + 17)
      [ .base (.ADDI .x10 .x19 (0 : BitVec 12)), .base (.ADDI .x11 .x20 (0 : BitVec 12))
      , .base (.ADDI .x12 .x21 (0 : BitVec 12)), .base (.ADD .x13 .x21 .x22)
      , .base (.ADDI .x14 .x0 (0 : BitVec 12)), .base (.ADDI .x15 .x0 (0 : BitVec 12))
      , .base (.JAL .x1 (relJalOff (myBase + 17 + 6) T.U.M.bLLL)) ] :=
    hslice.of_subslice_eq (off := 17) (by rw [fpUVec28PrimalCode_length]; simp only [List.length_cons, List.length_nil]; decide)
      (by rw [show myBase + 17 + 6 = myBase + 23 by omega]; rfl)
  have hsl_fp : SliceAt image (myBase + 29)
      [ .base (.ADDI .x10 .x19 (0 : BitVec 12)), .base (.ADDI .x11 .x20 (0 : BitVec 12))
      , .base (.ADD .x12 .x21 .x25), .base (.ADDI .x13 .x0 (28 : BitVec 12))
      , .base (.JAL .x1 (relJalOff (myBase + 29 + 4) T.bS8Prim28)) ] :=
    hslice.of_subslice_eq (off := 29) (by rw [fpUVec28PrimalCode_length]; simp only [List.length_cons, List.length_nil]; decide)
      (by rw [show myBase + 29 + 4 = myBase + 33 by omega]; rfl)
  have hsl_fsr : SliceAt image (myBase + 34)
      [ .base (.ADDI .x10 .x19 (0 : BitVec 12)), .base (.ADDI .x11 .x20 (0 : BitVec 12))
      , .base (.ADD .x12 .x21 .x25), .base (.ADDI .x13 .x12 (1 : BitVec 12))
      , .base (.JAL .x1 (relJalOff (myBase + 34 + 4) T.U.M.bSizeRedRng)) ] :=
    hslice.of_subslice_eq (off := 34) (by rw [fpUVec28PrimalCode_length]; simp only [List.length_cons, List.length_nil]; decide)
      (by rw [show myBase + 34 + 4 = myBase + 38 by omega]; rfl)
  have hsl_flll : SliceAt image (myBase + 39)
      [ .base (.ADDI .x10 .x19 (0 : BitVec 12)), .base (.ADDI .x11 .x20 (0 : BitVec 12))
      , .base (.ADDI .x12 .x21 (0 : BitVec 12)), .base (.ADD .x13 .x21 .x22)
      , .base (.ADDI .x14 .x0 (0 : BitVec 12)), .base (.ADDI .x15 .x0 (0 : BitVec 12))
      , .base (.JAL .x1 (relJalOff (myBase + 39 + 6) T.U.M.bLLL)) ] :=
    hslice.of_subslice_eq (off := 39) (by rw [fpUVec28PrimalCode_length]; simp only [List.length_cons, List.length_nil]; decide)
      (by rw [show myBase + 39 + 6 = myBase + 45 by omega]; rfl)
  have hsl_bd : SliceAt image (myBase + 49)
      [ .base (.ADDI .x10 .x19 (0 : BitVec 12)), .base (.ADDI .x11 .x20 (0 : BitVec 12))
      , .base (.ADD .x12 .x21 .x25), .base (.ADDI .x13 .x0 (28 : BitVec 12))
      , .base (.JAL .x1 (relJalOff (myBase + 49 + 4) T.bS8Dual28)) ] :=
    hslice.of_subslice_eq (off := 49) (by rw [fpUVec28PrimalCode_length]; simp only [List.length_cons, List.length_nil]; decide)
      (by rw [show myBase + 49 + 4 = myBase + 53 by omega]; rfl)
  have hsl_blll : SliceAt image (myBase + 54)
      [ .base (.ADDI .x10 .x19 (0 : BitVec 12)), .base (.ADDI .x11 .x20 (0 : BitVec 12))
      , .base (.ADDI .x12 .x21 (0 : BitVec 12)), .base (.ADD .x13 .x21 .x22)
      , .base (.ADDI .x14 .x0 (0 : BitVec 12)), .base (.ADDI .x15 .x0 (0 : BitVec 12))
      , .base (.JAL .x1 (relJalOff (myBase + 54 + 6) T.U.M.bLLL)) ] :=
    hslice.of_subslice_eq (off := 54) (by rw [fpUVec28PrimalCode_length]; simp only [List.length_cons, List.length_nil]; decide)
      (by rw [show myBase + 54 + 6 = myBase + 60 by omega]; rfl)
  have hsl_np : SliceAt image (myBase + 66)
      [ .base (.ADDI .x10 .x19 (0 : BitVec 12)), .base (.ADDI .x11 .x20 (0 : BitVec 12))
      , .base (.ADDI .x12 .x21 (0 : BitVec 12)), .base (.ADDI .x13 .x0 (28 : BitVec 12))
      , .base (.JAL .x1 (relJalOff (myBase + 66 + 4) T.bS8Prim28)) ] :=
    hslice.of_subslice_eq (off := 66) (by rw [fpUVec28PrimalCode_length]; simp only [List.length_cons, List.length_nil]; decide)
      (by rw [show myBase + 66 + 4 = myBase + 70 by omega]; rfl)
  have hsl_nsr : SliceAt image (myBase + 71)
      [ .base (.ADDI .x10 .x19 (0 : BitVec 12)), .base (.ADDI .x11 .x20 (0 : BitVec 12))
      , .base (.ADDI .x12 .x21 (0 : BitVec 12)), .base (.ADDI .x13 .x21 (1 : BitVec 12))
      , .base (.JAL .x1 (relJalOff (myBase + 71 + 4) T.U.M.bSizeRedRng)) ] :=
    hslice.of_subslice_eq (off := 71) (by rw [fpUVec28PrimalCode_length]; simp only [List.length_cons, List.length_nil]; decide)
      (by rw [show myBase + 71 + 4 = myBase + 75 by omega]; rfl)
  obtain ⟨s1, r1, hp1, hm1, h18_1, h19_1, h20_1, h21_1, h22_1, h23_1, hcs1, hsave1⟩ :=
    s8Pro8_spec hsl_pro mem (by decide) (by decide) hpc hra hx10 hx11 hx12 hx13 hx14
  -- Initial fpLLLRange [17..23] + t = 0 [24]
  obtain ⟨sL, rL, hpL, hmL, hcsL, hT0⟩ := s8_exec_lll_add hsl_lll (by omega) (by have := hT.hU.hM.hbLLL; omega)
    C.hP_mem
    ⟨C.hT_mem 0, fun s rt' hrt hpc' hra' ⟨h10, h11, h12, h13, h14, h15⟩ hPs =>
      C.initLLL.run s rt' hrt hpc' hra' ⟨h10.trans h19_1, h11.trans h20_1, h12.trans h21_1,
        by rw [h13, h21_1, h22_1, bv64_add], h14, h15⟩ hPs⟩
    hp1 (C.hP_stk s0 s1 hm1 hP)
  obtain ⟨s2, r2, hp2, hm2, h24_2, hr2⟩ := step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 24) (hfl 24 (by decide)) hpL) hpL (by decide)
  have hcs2_1 : ∀ r, IsCalleeSaved r → r ≠ .x1 → r ≠ .x24 → s2.getReg r = s1.getReg r := fun r hr h1 h24 =>
    (hr2 r h24).trans (hcsL r hr h1)
  -- Outer tour loop: t = 0 .. tours
  set cyTour := (n - 27) * (C.cyP28 + C.cySR + C.cyD28 + 2 * C.cyLLL + 45) + 20
  have htour : ∀ t ≤ tours, ∃ st : State, GuardedRunsLe regions image s2 st (t * cyTour) (t * cyTour) ∧
      st.pc = pcAt (myBase + 25) ∧ st.getReg .x24 = BitVec.ofNat 64 t ∧
      (∀ r, IsCalleeSaved r → r ≠ .x1 → r ≠ .x24 → r ≠ .x25 → st.getReg r = s1.getReg r) ∧
      MemExcept s2 st (S8WorkMod sb 512) ∧ C.TourInv t st := by
    intro t; induction t with
    | zero =>
      intro _; refine ⟨s2, by rw [Nat.zero_mul]; exact GuardedRunsLe.zero _ _ _, hp2, by rw [h24_2]; decide,
        fun r hr h1 h24 _ => hcs2_1 r hr h1 h24, MemExcept.refl _ _, C.hT_mem 0 sL s2 hm2.symm hT0⟩
    | succ t ih =>
      intro ht
      obtain ⟨st, rt, hpt, h24t, hcst, hmt, hTt⟩ := ih (by omega)
      have h19t : st.getReg .x19 = BitVec.ofNat 64 sb := (hcst .x19 (by decide) (by decide) (by decide) (by decide)).trans h19_1
      have h20t : st.getReg .x20 = BitVec.ofNat 64 k := (hcst .x20 (by decide) (by decide) (by decide) (by decide)).trans h20_1
      have h21t : st.getReg .x21 = BitVec.ofNat 64 a := (hcst .x21 (by decide) (by decide) (by decide) (by decide)).trans h21_1
      have h22t : st.getReg .x22 = BitVec.ofNat 64 n := (hcst .x22 (by decide) (by decide) (by decide) (by decide)).trans h22_1
      have h23t : st.getReg .x23 = BitVec.ofNat 64 tours := (hcst .x23 (by decide) (by decide) (by decide) (by decide)).trans h23_1
      obtain ⟨f0, rf0, hpf0, hmf0, hrf0⟩ := step_bgeu_nt_ex (regions := regions) (fetch_of_slice hslice (k := 25) (hfl 25 (by decide)) hpt) hpt
        (by rw [h24t, h23t, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]; omega)
      obtain ⟨f1, rf1, hpf1, hmf1, h25_f1, hrf1⟩ := step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 26) (hfl 26 (by decide)) hpf0) hpf0 (by decide)
      have hmf1_t : f1.mem = st.mem := hmf1.trans hmf0
      -- Forward sweep: i = 0 .. n - 27
      have hfwd : ∀ i ≤ n - 27, ∃ sf' : State, GuardedRunsLe regions image f1 sf' (i * (C.cyP28 + C.cySR + C.cyLLL + 23)) (i * (C.cyP28 + C.cySR + C.cyLLL + 23)) ∧
          sf'.pc = pcAt (myBase + 27) ∧ sf'.getReg .x25 = BitVec.ofNat 64 i ∧
          (∀ r, IsCalleeSaved r → r ≠ .x1 → r ≠ .x25 → sf'.getReg r = st.getReg r) ∧
          MemExcept f1 sf' (S8WorkMod sb 512) ∧ C.FwdInv t i sf' := by
        intro i; induction i with
        | zero =>
          intro _; refine ⟨f1, by rw [Nat.zero_mul]; exact GuardedRunsLe.zero _ _ _, hpf1, by rw [h25_f1]; decide,
            fun r _ _ h25 => (hrf1 r h25).trans (hrf0 r), MemExcept.refl _ _,
            C.hF_mem t 0 st f1 hmf1_t.symm (C.fwdStart t (by omega) st hTt)⟩
        | succ i ihi =>
          intro hi
          obtain ⟨si, ri, hpi, h25i, hcsi, hmi, hFi⟩ := ihi (by omega)
          obtain ⟨a0, ra0, hpa0, hma0, h5_0, hra0⟩ := step_addi_ex (regions := regions) (fetch_of_slice hslice (k := 27) (hfl 27 (by decide)) hpi) hpi (by decide)
          have h5_n27 : a0.getReg .x5 = BitVec.ofNat 64 (n - 27) := by
            rw [h5_0, hcsi .x22 (by decide) (by decide) (by decide), h22t]; exact u28_sub_const (c := 27) (by omega) (by decide) (by omega)
          obtain ⟨a1, ra1, hpa1, hma1, hra1⟩ := step_bgeu_nt_ex (regions := regions) (fetch_of_slice hslice (k := 28) (hfl 28 (by decide)) hpa0) hpa0
            (by rw [hra0 .x25 (by decide), h25i, h5_n27, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]; omega)
          have hcs_a1 : ∀ r, IsCalleeSaved r → r ≠ .x1 → a1.getReg r = si.getReg r := fun r hr _ => (hra1 r).trans (hra0 r (s8m_cs_ne hr).1)
          obtain ⟨sA, rA, hpA, hmA, hcsA, hMA⟩ := s8_exec_call4_add_li_r hsl_fp (by omega) (by have := hT.hbS8Prim; omega) ⟨by decide, by decide⟩
            (C.hF_mem t i)
            ⟨(C.fwdP28 t (by omega) i (by omega)).q_mem, fun s rt' hrt hpc' hra' ⟨h10, h11, h12, h13⟩ hP' =>
              (C.fwdP28 t (by omega) i (by omega)).run s rt' hrt hpc' hra'
                ⟨h10.trans ((hcs_a1 .x19 (by decide) (by decide)).trans ((hcsi .x19 (by decide) (by decide) (by decide)).trans h19t)),
                 h11.trans ((hcs_a1 .x20 (by decide) (by decide)).trans ((hcsi .x20 (by decide) (by decide) (by decide)).trans h20t)),
                 by rw [h12, hcs_a1 .x21 (by decide) (by decide), hcsi .x21 (by decide) (by decide) (by decide), h21t, hcs_a1 .x25 (by decide) (by decide), h25i, bv64_add],
                 by rw [h13]; decide⟩ hP'⟩
            hpa1 (C.hF_mem t i si a1 (hma1.trans hma0).symm hFi)
          have hcsA' : ∀ r, IsCalleeSaved r → r ≠ .x1 → sA.getReg r = si.getReg r := fun r hr h1 => (hcsA r hr h1).trans (hcs_a1 r hr h1)
          obtain ⟨sB, rB, hpB, hmB, hcsB, hMB⟩ := s8_exec_call4_add_inc_r hsl_fsr (by omega) (by have := hT.hU.hM.hbSizeRedR; omega) ⟨by decide, by decide⟩
            (C.fwdP28 t (by omega) i (by omega)).q_mem
            ⟨(C.fwdSR t (by omega) i (by omega)).q_mem, fun s rt' hrt hpc' hra' ⟨h10, h11, h12, h13⟩ hP' =>
              (C.fwdSR t (by omega) i (by omega)).run s rt' hrt hpc' hra'
                ⟨h10.trans ((hcsA' .x19 (by decide) (by decide)).trans ((hcsi .x19 (by decide) (by decide) (by decide)).trans h19t)),
                 h11.trans ((hcsA' .x20 (by decide) (by decide)).trans ((hcsi .x20 (by decide) (by decide) (by decide)).trans h20t)),
                 by rw [h12, hcsA' .x21 (by decide) (by decide), hcsi .x21 (by decide) (by decide) (by decide), h21t, hcsA' .x25 (by decide) (by decide), h25i, bv64_add],
                 by rw [h13, hcsA' .x21 (by decide) (by decide), hcsi .x21 (by decide) (by decide) (by decide), h21t, hcsA' .x25 (by decide) (by decide), h25i, bv64_add, show signExtend12 (1 : BitVec 12) = BitVec.ofNat 64 1 by decide, bv64_add]⟩ hP'⟩
            hpA hMA
          have hcsB' : ∀ r, IsCalleeSaved r → r ≠ .x1 → sB.getReg r = si.getReg r := fun r hr h1 => (hcsB r hr h1).trans (hcsA' r hr h1)
          obtain ⟨sC, rC, hpC, hmC, hcsC, hFC⟩ := s8_exec_lll_add hsl_flll (by omega) (by have := hT.hU.hM.hbLLL; omega)
            (C.fwdSR t (by omega) i (by omega)).q_mem
            ⟨(C.fwdLLL t (by omega) i (by omega)).q_mem, fun s rt' hrt hpc' hra' ⟨h10, h11, h12, h13, h14, h15⟩ hP' =>
              (C.fwdLLL t (by omega) i (by omega)).run s rt' hrt hpc' hra'
                ⟨h10.trans ((hcsB' .x19 (by decide) (by decide)).trans ((hcsi .x19 (by decide) (by decide) (by decide)).trans h19t)),
                 h11.trans ((hcsB' .x20 (by decide) (by decide)).trans ((hcsi .x20 (by decide) (by decide) (by decide)).trans h20t)),
                 h12.trans ((hcsB' .x21 (by decide) (by decide)).trans ((hcsi .x21 (by decide) (by decide) (by decide)).trans h21t)),
                 by rw [h13, hcsB' .x21 (by decide) (by decide), hcsi .x21 (by decide) (by decide) (by decide), h21t, hcsB' .x22 (by decide) (by decide), hcsi .x22 (by decide) (by decide) (by decide), h22t, bv64_add], h14, h15⟩ hP'⟩
            hpB hMB
          obtain ⟨c1, rc1, hpc1, hmc1, h25_c1, hrc1⟩ := step_addi_nat_ex (regions := regions) (off := 1)
            (fetch_of_slice hslice (k := 46) (hfl 46 (by decide)) hpC) hpC (by decide)
            ((hcsC .x25 (by decide) (by decide)).trans ((hcsB' .x25 (by decide) (by decide)).trans h25i)) (by decide)
          obtain ⟨c2, rc2, hpc2, hmc2, hrc2⟩ := step_j_ex (regions := regions) (fetch_of_slice hslice (k := 47) (hfl 47 (by decide)) hpc1) hpc1
            (s8m_pcAt_jl myBase (fromIdx := 47) (toIdx := 27) (by decide) (by decide))
          have rstep := ((((GuardedRunsLe.of_exact (ra0.thenDo ra1)).thenDo rA).thenDo rB).thenDo rC).thenDo (GuardedRunsLe.of_exact (rc1.thenDo rc2))
          have hcy_f : i * (C.cyP28 + C.cySR + C.cyLLL + 23) + (2 + (C.cyP28 + 5) + (C.cySR + 5) + (C.cyLLL + 7) + 2) ≤ (i + 1) * (C.cyP28 + C.cySR + C.cyLLL + 23) := by
            rw [Nat.add_mul, Nat.one_mul]; omega
          refine ⟨c2, (ri.thenDo rstep).mono hcy_f hcy_f, hpc2, (hrc2 .x25).trans h25_c1,
            fun r hr h1 h25 => (hrc2 r).trans ((hrc1 r h25).trans ((hcsC r hr h1).trans ((hcsB' r hr h1).trans (hcsi r hr h1 h25)))),
            fun ad had hn => by
              have : rdW c2 ad = rdW sC ad := by unfold rdW MachineState.getMem; rw [hmc2, hmc1]
              rw [this, hmC.rdW_eq had hn, hmB.rdW_eq had hn, hmA.rdW_eq had hn]; have : rdW a1 ad = rdW si ad := by unfold rdW MachineState.getMem; rw [hma1, hma0]
              rw [this, hmi.rdW_eq had hn],
            C.hF_mem t (i + 1) sC c2 (hmc2.trans hmc1).symm hFC⟩
      obtain ⟨sF, rF, hpF, h25F, hcsF, hmF, hFF⟩ := hfwd (n - 27) le_rfl
      -- Exit forward sweep [27..28 -> 48], init backward sweep [48]
      obtain ⟨e0, re0, hpe0, hme0, h5_e0, hre0⟩ := step_addi_ex (regions := regions) (fetch_of_slice hslice (k := 27) (hfl 27 (by decide)) hpF) hpF (by decide)
      have h5_n27' : e0.getReg .x5 = BitVec.ofNat 64 (n - 27) := by
        rw [h5_e0, hcsF .x22 (by decide) (by decide) (by decide), h22t]; exact u28_sub_const (c := 27) (by omega) (by decide) (by omega)
      obtain ⟨e1, re1, hpe1, hme1, hre1⟩ := step_bgeu_taken_ex (regions := regions) (fetch_of_slice hslice (k := 28) (hfl 28 (by decide)) hpe0) hpe0
        (by rw [h5_n27', hre0 .x25 (by decide), h25F]) (s8m_pcAt_br myBase (fromIdx := 28) (toIdx := 48) (by decide) (by decide))
      obtain ⟨e2, re2, hpe2, hme2, h25_e2, hre2⟩ := step_addi_ex (regions := regions) (fetch_of_slice hslice (k := 48) (hfl 48 (by decide)) hpe1) hpe1 (by decide)
      have hme2_F : e2.mem = sF.mem := hme2.trans (hme1.trans hme0)
      have h25_init : e2.getReg .x25 = BitVec.ofNat 64 (n - 28) := by
        rw [h25_e2, hre1 .x22, hre0 .x22 (by decide), hcsF .x22 (by decide) (by decide) (by decide), h22t]
        exact u28_sub_const (c := 28) (by omega) (by decide) (by omega)
      have hcs_e2 : ∀ r, IsCalleeSaved r → r ≠ .x1 → r ≠ .x25 → e2.getReg r = st.getReg r := fun r hr h1 h25 =>
        (hre2 r h25).trans ((hre1 r).trans ((hre0 r (s8m_cs_ne hr).1).trans (hcsF r hr h1 h25)))
      -- Backward sweep: d = 0 .. n - 28 (before last step d = n - 28)
      have hbwd : ∀ d ≤ n - 28, ∃ sb' : State, GuardedRunsLe regions image e2 sb' (d * (C.cyD28 + C.cyLLL + 17)) (d * (C.cyD28 + C.cyLLL + 17)) ∧
          sb'.pc = pcAt (myBase + 49) ∧ sb'.getReg .x25 = BitVec.ofNat 64 (n - 28 - d) ∧
          (∀ r, IsCalleeSaved r → r ≠ .x1 → r ≠ .x25 → sb'.getReg r = st.getReg r) ∧
          MemExcept e2 sb' (S8WorkMod sb 512) ∧ C.BwdInv t d sb' := by
        intro d; induction d with
        | zero =>
          intro _; refine ⟨e2, by rw [Nat.zero_mul]; exact GuardedRunsLe.zero _ _ _, hpe2, by rw [Nat.sub_zero]; exact h25_init,
            hcs_e2, MemExcept.refl _ _, C.hB_mem t 0 sF e2 hme2_F.symm (C.bwdStart t (by omega) sF hFF)⟩
        | succ d ihd =>
          intro hd
          obtain ⟨sd, rd, hpd, h25d, hcsd, hmd, hBd⟩ := ihd (by omega)
          obtain ⟨sA, rA, hpA, hmA, hcsA, hMA⟩ := s8_exec_call4_add_li_r hsl_bd (by omega) (by have := hT.hbS8Dual; omega) ⟨by decide, by decide⟩
            (C.hB_mem t d)
            ⟨(C.bwdD28 t (by omega) d (by omega)).q_mem, fun s rt' hrt hpc' hra' ⟨h10, h11, h12, h13⟩ hP' =>
              (C.bwdD28 t (by omega) d (by omega)).run s rt' hrt hpc' hra'
                ⟨h10.trans ((hcsd .x19 (by decide) (by decide) (by decide)).trans h19t),
                 h11.trans ((hcsd .x20 (by decide) (by decide) (by decide)).trans h20t),
                 by rw [h12, hcsd .x21 (by decide) (by decide) (by decide), h21t, h25d, bv64_add],
                 by rw [h13]; decide⟩ hP'⟩
            hpd hBd
          have hcsA' : ∀ r, IsCalleeSaved r → r ≠ .x1 → sA.getReg r = sd.getReg r := hcsA
          obtain ⟨sB, rB, hpB, hmB, hcsB, hBA⟩ := s8_exec_lll_add hsl_blll (by omega) (by have := hT.hU.hM.hbLLL; omega)
            (C.bwdD28 t (by omega) d (by omega)).q_mem
            ⟨(C.bwdLLL t (by omega) d (by omega)).q_mem, fun s rt' hrt hpc' hra' ⟨h10, h11, h12, h13, h14, h15⟩ hP' =>
              (C.bwdLLL t (by omega) d (by omega)).run s rt' hrt hpc' hra'
                ⟨h10.trans ((hcsA' .x19 (by decide) (by decide)).trans ((hcsd .x19 (by decide) (by decide) (by decide)).trans h19t)),
                 h11.trans ((hcsA' .x20 (by decide) (by decide)).trans ((hcsd .x20 (by decide) (by decide) (by decide)).trans h20t)),
                 h12.trans ((hcsA' .x21 (by decide) (by decide)).trans ((hcsd .x21 (by decide) (by decide) (by decide)).trans h21t)),
                 by rw [h13, hcsA' .x21 (by decide) (by decide), hcsd .x21 (by decide) (by decide) (by decide), h21t, hcsA' .x22 (by decide) (by decide), hcsd .x22 (by decide) (by decide) (by decide), h22t, bv64_add], h14, h15⟩ hP'⟩
            hpA hMA
          have h25B : sB.getReg .x25 = BitVec.ofNat 64 (n - 28 - d) := (hcsB .x25 (by decide) (by decide)).trans ((hcsA' .x25 (by decide) (by decide)).trans h25d)
          have hne0 : sB.getReg .x25 ≠ sB.getReg .x0 := by
            rw [h25B, getReg_x0]; intro h; have h1 := congrArg BitVec.toNat h
            rw [bv64_toNat_eq (by omega), show (0#64).toNat = 0 from rfl] at h1; exact absurd h1 (by omega)
          obtain ⟨g0, rg0, hpg0, hmg0, hrg0⟩ := step_beq_nt_ex (regions := regions) (fetch_of_slice hslice (k := 61) (hfl 61 (by decide)) hpB) hpB hne0
          obtain ⟨g1, rg1, hpg1, hmg1, h25_g1, hrg1⟩ := step_addi_ex (regions := regions) (fetch_of_slice hslice (k := 62) (hfl 62 (by decide)) hpg0) hpg0 (by decide)
          obtain ⟨g2, rg2, hpg2, hmg2, hrg2⟩ := step_j_ex (regions := regions) (fetch_of_slice hslice (k := 63) (hfl 63 (by decide)) hpg1) hpg1
            (s8m_pcAt_jl myBase (fromIdx := 63) (toIdx := 49) (by decide) (by decide))
          have hmg2_B : g2.mem = sB.mem := hmg2.trans (hmg1.trans hmg0)
          have h25_next : g2.getReg .x25 = BitVec.ofNat 64 (n - 28 - (d + 1)) := by
            rw [hrg2 .x25, h25_g1, hrg0 .x25, h25B, show n - 28 - (d + 1) = (n - 28 - d) - 1 by omega]
            exact u28_sub_const (c := 1) (by omega) (by decide) (by omega)
          have hcy_b : d * (C.cyD28 + C.cyLLL + 17) + ((C.cyD28 + 5) + (C.cyLLL + 7) + 3) ≤ (d + 1) * (C.cyD28 + C.cyLLL + 17) := by
            rw [Nat.add_mul, Nat.one_mul]; omega
          refine ⟨g2, (rd.thenDo ((rA.thenDo rB).thenDo (GuardedRunsLe.of_exact ((rg0.thenDo rg1).thenDo rg2)))).mono hcy_b hcy_b,
            hpg2, h25_next,
            fun r hr h1 h25 => (hrg2 r).trans ((hrg1 r h25).trans ((hrg0 r).trans ((hcsB r hr h1).trans ((hcsA' r hr h1).trans (hcsd r hr h1 h25))))),
            fun ad had hn => by
              have : rdW g2 ad = rdW sB ad := by unfold rdW MachineState.getMem; rw [hmg2_B]
              rw [this, hmB.rdW_eq had hn, hmA.rdW_eq had hn, hmd.rdW_eq had hn],
            C.hB_mem t (d + 1) sB g2 hmg2_B.symm hBA⟩
      -- Final backward iteration d = n - 28 (i = 0) -> BEQ taken to 64 -> t += 1 -> goto 25
      obtain ⟨sD, rD, hpD, h25D, hcsD, hmD, hBD⟩ := hbwd (n - 28) le_rfl
      obtain ⟨sAL, rAL, hpAL, hmAL, hcsAL, hMAL⟩ := s8_exec_call4_add_li_r hsl_bd (by omega) (by have := hT.hbS8Dual; omega) ⟨by decide, by decide⟩
        (C.hB_mem t (n - 28))
        ⟨(C.bwdD28 t (by omega) (n - 28) le_rfl).q_mem, fun s rt' hrt hpc' hra' ⟨h10, h11, h12, h13⟩ hP' =>
          (C.bwdD28 t (by omega) (n - 28) le_rfl).run s rt' hrt hpc' hra'
            ⟨h10.trans ((hcsD .x19 (by decide) (by decide) (by decide)).trans h19t),
             h11.trans ((hcsD .x20 (by decide) (by decide) (by decide)).trans h20t),
             by rw [h12, hcsD .x21 (by decide) (by decide) (by decide), h21t, h25D, bv64_add],
             by rw [h13]; decide⟩ hP'⟩
        hpD hBD
      obtain ⟨sBL, rBL, hpBL, hmBL, hcsBL, hBAL⟩ := s8_exec_lll_add hsl_blll (by omega) (by have := hT.hU.hM.hbLLL; omega)
        (C.bwdD28 t (by omega) (n - 28) le_rfl).q_mem
        ⟨(C.bwdLLL t (by omega) (n - 28) le_rfl).q_mem, fun s rt' hrt hpc' hra' ⟨h10, h11, h12, h13, h14, h15⟩ hP' =>
          (C.bwdLLL t (by omega) (n - 28) le_rfl).run s rt' hrt hpc' hra'
            ⟨h10.trans ((hcsAL .x19 (by decide) (by decide)).trans ((hcsD .x19 (by decide) (by decide) (by decide)).trans h19t)),
             h11.trans ((hcsAL .x20 (by decide) (by decide)).trans ((hcsD .x20 (by decide) (by decide) (by decide)).trans h20t)),
             h12.trans ((hcsAL .x21 (by decide) (by decide)).trans ((hcsD .x21 (by decide) (by decide) (by decide)).trans h21t)),
             by rw [h13, hcsAL .x21 (by decide) (by decide), hcsD .x21 (by decide) (by decide) (by decide), h21t, hcsAL .x22 (by decide) (by decide), hcsD .x22 (by decide) (by decide) (by decide), h22t, bv64_add], h14, h15⟩ hP'⟩
        hpAL hMAL
      obtain ⟨k0, rk0, hpk0, hmk0, hrk0⟩ := step_beq_taken_ex (regions := regions) (fetch_of_slice hslice (k := 61) (hfl 61 (by decide)) hpBL) hpBL
        (by rw [hcsBL .x25 (by decide) (by decide), hcsAL .x25 (by decide) (by decide), h25D, Nat.sub_self, getReg_x0]) (s8m_pcAt_br myBase (fromIdx := 61) (toIdx := 64) (by decide) (by decide))
      obtain ⟨k1, rk1, hpk1, hmk1, h24_k1, hrk1⟩ := step_addi_nat_ex (regions := regions) (off := 1)
        (fetch_of_slice hslice (k := 64) (hfl 64 (by decide)) hpk0) hpk0 (by decide)
        ((hrk0 .x24).trans ((hcsBL .x24 (by decide) (by decide)).trans ((hcsAL .x24 (by decide) (by decide)).trans ((hcsD .x24 (by decide) (by decide) (by decide)).trans h24t)))) (by decide)
      obtain ⟨k2, rk2, hpk2, hmk2, hrk2⟩ := step_j_ex (regions := regions) (fetch_of_slice hslice (k := 65) (hfl 65 (by decide)) hpk1) hpk1
        (s8m_pcAt_jl myBase (fromIdx := 65) (toIdx := 25) (by decide) (by decide))
      have hmk2_BL : k2.mem = sBL.mem := hmk2.trans (hmk1.trans hmk0)
      have r_one_tour := (((((((GuardedRunsLe.of_exact (rf0.thenDo rf1)).thenDo rF).thenDo
        (GuardedRunsLe.of_exact ((re0.thenDo re1).thenDo re2))).thenDo rD).thenDo rAL).thenDo rBL).thenDo
        (GuardedRunsLe.of_exact ((rk0.thenDo rk1).thenDo rk2)))
      have hcy_t : 2 + (n - 27) * (C.cyP28 + C.cySR + C.cyLLL + 23) + 3 + (n - 28) * (C.cyD28 + C.cyLLL + 17) + (C.cyD28 + 5) + (C.cyLLL + 7) + 3 ≤ cyTour := by
        dsimp only [cyTour]
        have h1 : (n - 28) * (C.cyD28 + C.cyLLL + 17) + (C.cyD28 + C.cyLLL + 12) ≤ (n - 27) * (C.cyD28 + C.cyLLL + 17) := by
          rw [show n - 27 = (n - 28) + 1 by omega, Nat.add_mul, Nat.one_mul]; omega
        have h2 : (n - 27) * (C.cyP28 + C.cySR + C.cyLLL + 23) + (n - 27) * (C.cyD28 + C.cyLLL + 17) ≤ (n - 27) * (C.cyP28 + C.cySR + C.cyD28 + 2 * C.cyLLL + 45) := by
          rw [← Nat.mul_add]; exact Nat.mul_le_mul_left _ (by omega)
        omega
      have hcy_s : t * cyTour + (2 + (n - 27) * (C.cyP28 + C.cySR + C.cyLLL + 23) + 3 + (n - 28) * (C.cyD28 + C.cyLLL + 17) + (C.cyD28 + 5) + (C.cyLLL + 7) + 3) ≤ (t + 1) * cyTour := by
        rw [Nat.add_mul, Nat.one_mul]; clear * - hcy_t; omega
      refine ⟨k2, (rt.thenDo r_one_tour).mono hcy_s hcy_s, hpk2, (hrk2 .x24).trans h24_k1,
        fun r hr h1 h24 h25 => (hrk2 r).trans ((hrk1 r h24).trans ((hrk0 r).trans ((hcsBL r hr h1).trans ((hcsAL r hr h1).trans ((hcsD r hr h1 h25).trans (hcst r hr h1 h24 h25)))))),
        fun ad had hn => by
          have : rdW k2 ad = rdW sBL ad := by unfold rdW MachineState.getMem; rw [hmk2_BL]
          rw [this, hmBL.rdW_eq had hn, hmAL.rdW_eq had hn, hmD.rdW_eq had hn]; have : rdW e2 ad = rdW sF ad := by unfold rdW MachineState.getMem; rw [hme2_F]
          rw [this, hmF.rdW_eq had hn]; have : rdW f1 ad = rdW st ad := by unfold rdW MachineState.getMem; rw [hmf1_t]
          rw [this, hmt.rdW_eq had hn],
        C.bwdEnd t (by omega) k2 (by rw [show n - 27 = (n - 28) + 1 by omega]; exact C.hB_mem t ((n - 28) + 1) sBL k2 hmk2_BL.symm hBAL)⟩
  -- Exit tour loop [25 -> 66], run final fpS8Primal28 [66..70] + fpSizeRedRng [71..75] + s8Epi8 [76..85]
  obtain ⟨sT, rT, hpT, h24T, hcsT, hmT, hTT⟩ := htour tours le_rfl
  obtain ⟨z0, rz0, hpz0, hmz0, hrz0⟩ := step_bgeu_taken_ex (regions := regions) (fetch_of_slice hslice (k := 25) (hfl 25 (by decide)) hpT) hpT
    (by rw [h24T, hcsT .x23 (by decide) (by decide) (by decide) (by decide), h23_1]) (s8m_pcAt_br myBase (fromIdx := 25) (toIdx := 66) (by decide) (by decide))
  have hcs_z0 : ∀ r, IsCalleeSaved r → r ≠ .x1 → r ≠ .x24 → r ≠ .x25 → z0.getReg r = s1.getReg r := fun r hr h1 h24 h25 =>
    (hrz0 r).trans (hcsT r hr h1 h24 h25)
  obtain ⟨sN1, rN1, hpN1, hmN1, hcsN1, hMN1⟩ := s8_exec_call4_addi hsl_np (by omega) (by have := hT.hbS8Prim; omega)
    ⟨by decide, by decide⟩ ⟨by decide, by decide, by decide⟩ (C.hT_mem tours)
    ⟨C.finP28.q_mem, fun s rt' hrt hpc' hra' ⟨h10, h11, h12, h13⟩ hP' =>
      C.finP28.run s rt' hrt hpc' hra'
        ⟨h10.trans ((hcs_z0 .x19 (by decide) (by decide) (by decide) (by decide)).trans h19_1),
         h11.trans ((hcs_z0 .x20 (by decide) (by decide) (by decide) (by decide)).trans h20_1),
         h12.trans ((hcs_z0 .x21 (by decide) (by decide) (by decide) (by decide)).trans h21_1),
         by rw [h13, getReg_x0]; decide⟩ hP'⟩
    hpz0 (C.hT_mem tours sT z0 hmz0.symm hTT)
  have hcsN1' : ∀ r, IsCalleeSaved r → r ≠ .x1 → r ≠ .x24 → r ≠ .x25 → sN1.getReg r = s1.getReg r := fun r hr h1 h24 h25 =>
    (hcsN1 r hr h1).trans (hcs_z0 r hr h1 h24 h25)
  obtain ⟨sN2, rN2, hpN2, hmN2, hcsN2, hQN2⟩ := s8_exec_call4_addi hsl_nsr (by omega) (by have := hT.hU.hM.hbSizeRedR; omega)
    ⟨by decide, by decide⟩ ⟨by decide, by decide, by decide⟩ C.finP28.q_mem
    ⟨C.finSR.q_mem, fun s rt' hrt hpc' hra' ⟨h10, h11, h12, h13⟩ hP' =>
      C.finSR.run s rt' hrt hpc' hra'
        ⟨h10.trans ((hcsN1' .x19 (by decide) (by decide) (by decide) (by decide)).trans h19_1),
         h11.trans ((hcsN1' .x20 (by decide) (by decide) (by decide) (by decide)).trans h20_1),
         h12.trans ((hcsN1' .x21 (by decide) (by decide) (by decide) (by decide)).trans h21_1),
         by rw [h13, hcsN1' .x21 (by decide) (by decide) (by decide) (by decide), h21_1, show signExtend12 (1 : BitVec 12) = BitVec.ofNat 64 1 by decide, bv64_add]⟩ hP'⟩
    hpN1 hMN1
  have hsave_N2 : ∀ i < 9, rdW sN2 (sb + OFF_S0_STK + 512 + 8 * i) =
      match i with | 0 => pcAt ret | 1 => s0.getReg .x18 | 2 => s0.getReg .x19
                   | 3 => s0.getReg .x20 | 4 => s0.getReg .x21 | 5 => s0.getReg .x22
                   | 6 => s0.getReg .x23 | 7 => s0.getReg .x24 | _ => s0.getReg .x25 := fun i hi => by
    have hns : ¬S8WorkMod sb 512 (sb + OFF_S0_STK + 512 + 8 * i) := by unfold S8WorkMod InRange OFF_S0_STK OFF_FP_TB OFF_BESTX; omega
    rw [hmN2.rdW_eq (by unfold OFF_S0_STK; omega) hns, hmN1.rdW_eq (by unfold OFF_S0_STK; omega) hns]
    have : rdW z0 (sb + OFF_S0_STK + 512 + 8 * i) = rdW sT (sb + OFF_S0_STK + 512 + 8 * i) := by unfold rdW MachineState.getMem; rw [hmz0]
    rw [this, hmT.rdW_eq (by unfold OFF_S0_STK; omega) hns]
    have : rdW s2 (sb + OFF_S0_STK + 512 + 8 * i) = rdW sL (sb + OFF_S0_STK + 512 + 8 * i) := by unfold rdW MachineState.getMem; rw [hm2]
    rw [this, hmL.rdW_eq (by unfold OFF_S0_STK; omega) hns]; exact hsave1 i hi
  obtain ⟨sf, repi, hpcf, hmf, hcsf, _, _, _, _⟩ := s8Epi8_spec hsl_epi mem (by decide) (by decide) hret hpN2
    ((hcsN2 .x18 (by decide) (by decide)).trans ((hcsN1' .x18 (by decide) (by decide) (by decide) (by decide)).trans h18_1))
    hsave_N2
    (fun r hr h1 h18 h19 h20 h21 h22 h23 h24 h25 => (hcsN2 r hr h1).trans ((hcsN1' r hr h1 h24 h25).trans (hcs1 r hr h1 h18 h19 h20 h21 h22 h23 h24 h25)))
    hra
  have rtot := (((((((GuardedRunsLe.of_exact r1).thenDo rL).thenDo (GuardedRunsLe.of_exact r2)).thenDo rT).thenDo
    (GuardedRunsLe.of_exact rz0)).thenDo rN1).thenDo rN2).thenDo (GuardedRunsLe.of_exact repi)
  have hcy_fin : 17 + (C.cyLLL + 7) + 1 + tours * cyTour + 1 + (C.cyP28 + 5) + (C.cySR + 5) + 10 ≤ cyTot := by
    dsimp only [cyTour]; have := C.hcy; omega
  refine ⟨sf, rtot.mono hcy_fin hcy_fin, hpcf,
    fun ad had hn => by
      have hn512 : ¬S8WorkMod sb 512 ad := fun h => hn (by unfold S8WorkMod InRange at h ⊢; omega)
      have : rdW sf ad = rdW sN2 ad := by unfold rdW MachineState.getMem; rw [hmf]
      rw [this, hmN2.rdW_eq had hn512, hmN1.rdW_eq had hn512]
      have : rdW z0 ad = rdW sT ad := by unfold rdW MachineState.getMem; rw [hmz0]
      rw [this, hmT.rdW_eq had hn512]
      have : rdW s2 ad = rdW sL ad := by unfold rdW MachineState.getMem; rw [hm2]
      rw [this, hmL.rdW_eq had hn512, hm1.rdW_eq had (fun h => hn (Or.inl (by unfold InRange at h ⊢; omega)))],
    hcsf, C.hQ_mem sN2 sf hmf.symm hQN2⟩

end Submission.Step0