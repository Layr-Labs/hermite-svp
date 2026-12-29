import Submission.Step0.S8Svp28Sub
import Submission.Step0.GenFPLLL

/-!
# `S8` 1-Pass Size-Reduce Range & `UVec-DBKZ(16, T_pre = 2)` Engines (`S8Svp28Mid`)

100% relocatable over abstract `(regions : MemoryRegions)`, `(image : Image)`, `(myBase : Nat)`,
zero hardcoded PCs, preserving ALL `IsCalleeSaved`, using disjoint save frames inside `OFF_S0_STK`:
1. **`fpSizeRedRangeCode`** (`44` instrs, save frame `[256..304)`): 1-pass `SizeReduce` on `[lo, hi)`
   (`fpCholRow(mode=0) + fpSizeRed(trackPsi=0) + fpCholRow(mode=1) + fpStoreRow` per row) — preserves
   every `gsSq(i)` while refreshing `MU` & `D` to 384-bit accuracy with `|μ| ≤ 0.51`!
2. **`fpSweepPrimal16Code`** (`44` instrs, save frame `[320..376)`): forward primal `β = 16` sweep
   `cur = a .. a + cnt - 1` (`fpLLLRange + fpPrimalSvpRaw + fpSizeRedRange(cur, cur + 1)`).
3. **`fpSweepDual16Code`** (`39` instrs, save frame `[320..376)`): backward dual `β = 16` sweep
   `cur = a + cnt` down to `a + 1` (`fpLLLRange + fpDualSvpRaw`).
4. **`fpUVec16DualCode`** (`64` instrs, save frame `[384..440)`): `T_pre = 2` dual-mirror
   `UVec-DBKZ(16)` on `[a, a + n)` (`17 ≤ n ≤ 28`, matching `UVecDim65Cert.evalPrunedDBKZDual 16 2`).
5. **`fpUVec16PrimalCode`** (`63` instrs, save frame `[384..440)`): `T_pre = 2` primal-first
   `UVec-DBKZ(16)` on `[a, a + n)` (`17 ≤ n ≤ 28`, matching `UVecDim65Cert.evalPrunedDBKZ 16 2`).

Zero `sorry`, zero `native_decide`, zero bare `by simp`.
-/

set_option autoImplicit false
set_option maxRecDepth 2048
set_option maxHeartbeats 1200000

namespace Submission.Step0

open HermiteSVP.Riscv HermiteSVP.RiscvCandidate RiscvZkvm.Rv64 RiscvZkvm.Interpreter
open Submission.Common

-- =====================================================================
-- Section 1: Unified Code-Base Bundle & Reusable Prologue/Epilogue
-- =====================================================================

/-- Unified code-base bundle for `S8` middle-layer engines (`fpSizeRedRange`, `UVec-DBKZ(16)`). -/
structure S8MidBases where
  L           : Step0LLLBases
  S           : S8SubBases
  hB_eq       : S.B = L.B
  hGram_eq    : S.bGram = L.bGram
  hChol_eq    : S.bCholRow = L.bChol
  hStore_eq   : S.bStoreRow = L.bStore
  bLLL        : Nat
  bPrimRaw    : Nat
  bDualRaw    : Nat
  bSizeRedRng : Nat
  bSweepP16   : Nat
  bSweepD16   : Nat

/-- Worst-case cycle bound for ONE row of `fpSizeRedRangeCode` (`k ≤ 65`). -/
def SR_RNG_ROW_CYC : Nat := 550000000

theorem s8m_cs_ne {r : Reg} (h : IsCalleeSaved r) :
    r ≠ .x5 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x13 ∧ r ≠ .x14 ∧ r ≠ .x15 := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

theorem s8m_lui_0C0 :
    ((BitVec.ofNat 20 0x0C0).zeroExtend 32 <<< 12).signExtend 64 = BitVec.ofNat 64 OFF_S0_STK := by decide

theorem s8m_pcAt_br (b : Nat) {fromIdx toIdx : Nat}
    (hlo : -(4096 : Int) ≤ 4 * ((toIdx : Int) - (fromIdx : Int)))
    (hhi : 4 * ((toIdx : Int) - (fromIdx : Int)) < 4096) :
    pcAt (b + fromIdx) + signExtend13 (relBranchOff fromIdx toIdx) = pcAt (b + toIdx) :=
  pcAt_add_signExtend13_rel hlo hhi

theorem s8m_pcAt_jl (b : Nat) {fromIdx toIdx : Nat}
    (hlo : -(1048576 : Int) ≤ 4 * ((toIdx : Int) - (fromIdx : Int)))
    (hhi : 4 * ((toIdx : Int) - (fromIdx : Int)) < 1048576) :
    pcAt (b + fromIdx) + signExtend21 (relJalOff fromIdx toIdx) = pcAt (b + toIdx) :=
  pcAt_add_signExtend21_rel hlo hhi

/-- 6-register (`ra, x18..x23`) prologue saving to `[sb + OFF_S0_STK + off, +56)` (`14` instrs). -/
def s8Pro6 (off : Nat) : List Instruction :=
  [ .base (.LUI  .x5  (BitVec.ofNat 20 0x0C0))
  , .base (.ADD  .x5  .x10 .x5)
  , .base (.SD   .x5  .x1  (BitVec.ofNat 12 (off + 0)))
  , .base (.SD   .x5  .x18 (BitVec.ofNat 12 (off + 8)))
  , .base (.SD   .x5  .x19 (BitVec.ofNat 12 (off + 16)))
  , .base (.SD   .x5  .x20 (BitVec.ofNat 12 (off + 24)))
  , .base (.SD   .x5  .x21 (BitVec.ofNat 12 (off + 32)))
  , .base (.SD   .x5  .x22 (BitVec.ofNat 12 (off + 40)))
  , .base (.SD   .x5  .x23 (BitVec.ofNat 12 (off + 48)))
  , .base (.ADDI .x18 .x5  (0 : BitVec 12))
  , .base (.ADDI .x19 .x10 (0 : BitVec 12))
  , .base (.ADDI .x20 .x11 (0 : BitVec 12))
  , .base (.ADDI .x21 .x12 (0 : BitVec 12))
  , .base (.ADDI .x22 .x13 (0 : BitVec 12))
  ]

/-- 6-register (`ra, x18..x23`) epilogue restoring from `[x18 + off, +56)` & returning (`8` instrs). -/
def s8Epi6 (off : Nat) : List Instruction :=
  [ .base (.LD   .x1  .x18 (BitVec.ofNat 12 (off + 0)))
  , .base (.LD   .x23 .x18 (BitVec.ofNat 12 (off + 48)))
  , .base (.LD   .x22 .x18 (BitVec.ofNat 12 (off + 40)))
  , .base (.LD   .x21 .x18 (BitVec.ofNat 12 (off + 32)))
  , .base (.LD   .x20 .x18 (BitVec.ofNat 12 (off + 24)))
  , .base (.LD   .x19 .x18 (BitVec.ofNat 12 (off + 16)))
  , .base (.LD   .x18 .x18 (BitVec.ofNat 12 (off + 8)))
  , .base (.JALR .x0  .x1  (0 : BitVec 12))
  ]

theorem s8m_sext12 {off : Nat} (h : off < 2048) :
    signExtend12 (BitVec.ofNat 12 off) = BitVec.ofNat 64 off := by
  unfold signExtend12
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_signExtend, show min 64 12 = 12 by decide,
      BitVec.toInt_eq_toNat_cond, BitVec.toInt_eq_toNat_cond,
      BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : off < 2 ^ 12),
      Nat.mod_eq_of_lt (by omega : off < 2 ^ 64),
      if_pos (by omega), if_pos (by omega),
      Int.bmod_eq_of_le (by omega) (by omega)]

theorem s8Pro6_spec {regions : MemoryRegions} {image : Image}
    {base sb off a1 a2 a3 ret : Nat} {s0 : State}
    (hsl : SliceAt image base (s8Pro6 off)) (mem : Step0Mem regions image sb)
    (hoff8 : off % 8 = 0) (hoff_hi : off + 56 ≤ 2048)
    (hpc : s0.pc = pcAt base) (hra : s0.getReg .x1 = pcAt ret)
    (hx10 : s0.getReg .x10 = BitVec.ofNat 64 sb) (hx11 : s0.getReg .x11 = BitVec.ofNat 64 a1)
    (hx12 : s0.getReg .x12 = BitVec.ofNat 64 a2) (hx13 : s0.getReg .x13 = BitVec.ofNat 64 a3) :
    ∃ s1 : State, GuardedRuns regions image s0 s1 14 14 ∧
      s1.pc = pcAt (base + 14) ∧
      MemExcept s0 s1 (fun a => InRange a (sb + OFF_S0_STK + off) (sb + OFF_S0_STK + off + 56)) ∧
      s1.getReg .x18 = BitVec.ofNat 64 (sb + OFF_S0_STK) ∧
      s1.getReg .x19 = BitVec.ofNat 64 sb ∧ s1.getReg .x20 = BitVec.ofNat 64 a1 ∧
      s1.getReg .x21 = BitVec.ofNat 64 a2 ∧ s1.getReg .x22 = BitVec.ofNat 64 a3 ∧
      (∀ r, IsCalleeSaved r → r ≠ .x1 → r ≠ .x18 → r ≠ .x19 → r ≠ .x20 → r ≠ .x21 → r ≠ .x22 → r ≠ .x23 →
        s1.getReg r = s0.getReg r) ∧
      (∀ i < 7, rdW s1 (sb + OFF_S0_STK + off + 8 * i) =
        match i with | 0 => pcAt ret | 1 => s0.getReg .x18 | 2 => s0.getReg .x19
                     | 3 => s0.getReg .x20 | 4 => s0.getReg .x21 | 5 => s0.getReg .x22 | _ => s0.getReg .x23) := by
  have hsb := mem.hsb_lt
  have hstk : BufOk regions image (sb + OFF_S0_STK + off) 7 true := by
    have h := mem.sub_bufOk (byteOff := OFF_S0_STK + off) (words := 7)
      (by unfold OFF_S0_STK; omega) (by unfold OFF_S0_STK REGION_AB_BYTES; omega)
    rwa [← Nat.add_assoc] at h
  have hfl : ∀ t < 14, t < (s8Pro6 off).length := fun t ht => ht
  obtain ⟨p0, r0, hp0, hm0, h5_0, hr0⟩ := step_lui_ex (regions := regions) (fetch_of_slice hsl (k := 0) (hfl 0 (by decide)) hpc) hpc (by decide)
  obtain ⟨p1, r1, hp1, hm1, h5_1, hr1⟩ := step_add_ex (regions := regions) (fetch_of_slice hsl (k := 1) (hfl 1 (by decide)) hp0) hp0 (by decide)
  have h5_stk : p1.getReg .x5 = BitVec.ofNat 64 (sb + OFF_S0_STK) := by
    rw [h5_1, hr0 .x10 (by decide), hx10, h5_0, s8m_lui_0C0, bv64_add]
  have ha_i : ∀ i < 7, BitVec.ofNat 64 (sb + OFF_S0_STK) + signExtend12 (BitVec.ofNat 12 (off + 8 * i)) =
      BitVec.ofNat 64 (sb + OFF_S0_STK + off + 8 * i) := fun i hi => by
    rw [s8m_sext12 (by omega), bv64_add]; congr 1; omega
  obtain ⟨s1, rs1, hps1, hw1, hf1, hrs1⟩ := step_sd_buf_ex (regions := regions) (i := 0) (fetch_of_slice hsl (k := 2) (hfl 2 (by decide)) hp1) hp1 hstk (by decide) (by rw [h5_stk]; exact ha_i 0 (by decide))
  obtain ⟨s2, rs2, hps2, hw2, hf2, hrs2⟩ := step_sd_buf_ex (regions := regions) (i := 1) (fetch_of_slice hsl (k := 3) (hfl 3 (by decide)) hps1) hps1 hstk (by decide) (by rw [hrs1 .x5, h5_stk]; exact ha_i 1 (by decide))
  obtain ⟨s3, rs3, hps3, hw3, hf3, hrs3⟩ := step_sd_buf_ex (regions := regions) (i := 2) (fetch_of_slice hsl (k := 4) (hfl 4 (by decide)) hps2) hps2 hstk (by decide) (by rw [hrs2 .x5, hrs1 .x5, h5_stk]; exact ha_i 2 (by decide))
  obtain ⟨s4, rs4, hps4, hw4, hf4, hrs4⟩ := step_sd_buf_ex (regions := regions) (i := 3) (fetch_of_slice hsl (k := 5) (hfl 5 (by decide)) hps3) hps3 hstk (by decide) (by rw [hrs3 .x5, hrs2 .x5, hrs1 .x5, h5_stk]; exact ha_i 3 (by decide))
  obtain ⟨s5, rs5, hps5, hw5, hf5, hrs5⟩ := step_sd_buf_ex (regions := regions) (i := 4) (fetch_of_slice hsl (k := 6) (hfl 6 (by decide)) hps4) hps4 hstk (by decide) (by rw [hrs4 .x5, hrs3 .x5, hrs2 .x5, hrs1 .x5, h5_stk]; exact ha_i 4 (by decide))
  obtain ⟨s6, rs6, hps6, hw6, hf6, hrs6⟩ := step_sd_buf_ex (regions := regions) (i := 5) (fetch_of_slice hsl (k := 7) (hfl 7 (by decide)) hps5) hps5 hstk (by decide) (by rw [hrs5 .x5, hrs4 .x5, hrs3 .x5, hrs2 .x5, hrs1 .x5, h5_stk]; exact ha_i 5 (by decide))
  obtain ⟨s7, rs7, hps7, hw7, hf7, hrs7⟩ := step_sd_buf_ex (regions := regions) (i := 6) (fetch_of_slice hsl (k := 8) (hfl 8 (by decide)) hps6) hps6 hstk (by decide) (by rw [hrs6 .x5, hrs5 .x5, hrs4 .x5, hrs3 .x5, hrs2 .x5, hrs1 .x5, h5_stk]; exact ha_i 6 (by decide))
  obtain ⟨u1, ru1, hpu1, hmu1, h18_1, hru1⟩ := step_mv_ex (regions := regions) (fetch_of_slice hsl (k := 9) (hfl 9 (by decide)) hps7) hps7 (by decide)
  obtain ⟨u2, ru2, hpu2, hmu2, h19_2, hru2⟩ := step_mv_ex (regions := regions) (fetch_of_slice hsl (k := 10) (hfl 10 (by decide)) hpu1) hpu1 (by decide)
  obtain ⟨u3, ru3, hpu3, hmu3, h20_3, hru3⟩ := step_mv_ex (regions := regions) (fetch_of_slice hsl (k := 11) (hfl 11 (by decide)) hpu2) hpu2 (by decide)
  obtain ⟨u4, ru4, hpu4, hmu4, h21_4, hru4⟩ := step_mv_ex (regions := regions) (fetch_of_slice hsl (k := 12) (hfl 12 (by decide)) hpu3) hpu3 (by decide)
  obtain ⟨u5, ru5, hpu5, hmu5, h22_5, hru5⟩ := step_mv_ex (regions := regions) (fetch_of_slice hsl (k := 13) (hfl 13 (by decide)) hpu4) hpu4 (by decide)
  have hmu_7 : u5.mem = s7.mem := hmu5.trans (hmu4.trans (hmu3.trans (hmu2.trans hmu1)))
  have hhr_s7 : ∀ r, r ≠ .x5 → s7.getReg r = s0.getReg r := fun r hr =>
    (hrs7 r).trans ((hrs6 r).trans ((hrs5 r).trans ((hrs4 r).trans ((hrs3 r).trans ((hrs2 r).trans ((hrs1 r).trans ((hr1 r hr).trans (hr0 r hr))))))))
  have rtot := (((((((((((((r0.thenDo r1).thenDo rs1).thenDo rs2).thenDo rs3).thenDo rs4).thenDo rs5).thenDo rs6).thenDo rs7).thenDo ru1).thenDo ru2).thenDo ru3).thenDo ru4).thenDo ru5)
  refine ⟨u5, rtot, hpu5,
    fun a ha hn => by
      have h1 : rdW u5 a = rdW s7 a := by unfold rdW MachineState.getMem; rw [hmu_7]
      rw [h1, hf7 a ha (by unfold InRange at hn; omega), hf6 a ha (by unfold InRange at hn; omega),
          hf5 a ha (by unfold InRange at hn; omega), hf4 a ha (by unfold InRange at hn; omega),
          hf3 a ha (by unfold InRange at hn; omega), hf2 a ha (by unfold InRange at hn; omega),
          hf1 a ha (by unfold InRange at hn; omega)]
      unfold rdW MachineState.getMem; rw [hm1, hm0],
    by rw [hru5 .x18 (by decide), hru4 .x18 (by decide), hru3 .x18 (by decide), hru2 .x18 (by decide), h18_1, hrs7 .x5, hrs6 .x5, hrs5 .x5, hrs4 .x5, hrs3 .x5, hrs2 .x5, hrs1 .x5, h5_stk],
    by rw [hru5 .x19 (by decide), hru4 .x19 (by decide), hru3 .x19 (by decide), h19_2, hru1 .x10 (by decide), hhr_s7 .x10 (by decide), hx10],
    by rw [hru5 .x20 (by decide), hru4 .x20 (by decide), h20_3, hru2 .x11 (by decide), hru1 .x11 (by decide), hhr_s7 .x11 (by decide), hx11],
    by rw [hru5 .x21 (by decide), h21_4, hru3 .x12 (by decide), hru2 .x12 (by decide), hru1 .x12 (by decide), hhr_s7 .x12 (by decide), hx12],
    by rw [h22_5, hru4 .x13 (by decide), hru3 .x13 (by decide), hru2 .x13 (by decide), hru1 .x13 (by decide), hhr_s7 .x13 (by decide), hx13],
    fun r hcs h1 h18 h19 h20 h21 h22 h23 =>
      (hru5 r h22).trans ((hru4 r h21).trans ((hru3 r h20).trans ((hru2 r h19).trans ((hru1 r h18).trans (hhr_s7 r (s8m_cs_ne hcs).1))))),
    fun i hi => by
      have h1 : rdW u5 (sb + OFF_S0_STK + off + 8 * i) = rdW s7 (sb + OFF_S0_STK + off + 8 * i) := by unfold rdW MachineState.getMem; rw [hmu_7]
      rw [h1]
      match i, hi with
      | 0, _ => rw [hf7 _ (by unfold OFF_S0_STK; omega) (by omega), hf6 _ (by unfold OFF_S0_STK; omega) (by omega), hf5 _ (by unfold OFF_S0_STK; omega) (by omega), hf4 _ (by unfold OFF_S0_STK; omega) (by omega), hf3 _ (by unfold OFF_S0_STK; omega) (by omega), hf2 _ (by unfold OFF_S0_STK; omega) (by omega), hw1, hr1 .x1 (by decide), hr0 .x1 (by decide), hra]; rfl
      | 1, _ => rw [hf7 _ (by unfold OFF_S0_STK; omega) (by omega), hf6 _ (by unfold OFF_S0_STK; omega) (by omega), hf5 _ (by unfold OFF_S0_STK; omega) (by omega), hf4 _ (by unfold OFF_S0_STK; omega) (by omega), hf3 _ (by unfold OFF_S0_STK; omega) (by omega), hw2, hrs1 .x18, hr1 .x18 (by decide), hr0 .x18 (by decide)]; rfl
      | 2, _ => rw [hf7 _ (by unfold OFF_S0_STK; omega) (by omega), hf6 _ (by unfold OFF_S0_STK; omega) (by omega), hf5 _ (by unfold OFF_S0_STK; omega) (by omega), hf4 _ (by unfold OFF_S0_STK; omega) (by omega), hw3, hrs2 .x19, hrs1 .x19, hr1 .x19 (by decide), hr0 .x19 (by decide)]; rfl
      | 3, _ => rw [hf7 _ (by unfold OFF_S0_STK; omega) (by omega), hf6 _ (by unfold OFF_S0_STK; omega) (by omega), hf5 _ (by unfold OFF_S0_STK; omega) (by omega), hw4, hrs3 .x20, hrs2 .x20, hrs1 .x20, hr1 .x20 (by decide), hr0 .x20 (by decide)]; rfl
      | 4, _ => rw [hf7 _ (by unfold OFF_S0_STK; omega) (by omega), hf6 _ (by unfold OFF_S0_STK; omega) (by omega), hw5, hrs4 .x21, hrs3 .x21, hrs2 .x21, hrs1 .x21, hr1 .x21 (by decide), hr0 .x21 (by decide)]; rfl
      | 5, _ => rw [hf7 _ (by unfold OFF_S0_STK; omega) (by omega), hw6, hrs5 .x22, hrs4 .x22, hrs3 .x22, hrs2 .x22, hrs1 .x22, hr1 .x22 (by decide), hr0 .x22 (by decide)]; rfl
      | 6, _ => rw [hw7, hrs6 .x23, hrs5 .x23, hrs4 .x23, hrs3 .x23, hrs2 .x23, hrs1 .x23, hr1 .x23 (by decide), hr0 .x23 (by decide)]; rfl⟩

theorem s8Epi6_spec_ret2 {regions : MemoryRegions} {image : Image}
    {base sb off ret : Nat} {s0 sE : State}
    (hsl : SliceAt image base (s8Epi6 off)) (mem : Step0Mem regions image sb)
    (hoff8 : off % 8 = 0) (hoff_hi : off + 56 ≤ 2048) (hret : 0x1000 + 4 * ret < 2 ^ 64)
    (hpc : sE.pc = pcAt base) (hx18 : sE.getReg .x18 = BitVec.ofNat 64 (sb + OFF_S0_STK))
    (hsave : ∀ i < 7, rdW sE (sb + OFF_S0_STK + off + 8 * i) =
      match i with | 0 => pcAt ret | 1 => s0.getReg .x18 | 2 => s0.getReg .x19
                   | 3 => s0.getReg .x20 | 4 => s0.getReg .x21 | 5 => s0.getReg .x22 | _ => s0.getReg .x23)
    (hcs_oth : ∀ r, IsCalleeSaved r → r ≠ .x1 → r ≠ .x18 → r ≠ .x19 → r ≠ .x20 → r ≠ .x21 → r ≠ .x22 → r ≠ .x23 →
      sE.getReg r = s0.getReg r) (hra : s0.getReg .x1 = pcAt ret) :
    ∃ sf : State, GuardedRuns regions image sE sf 8 8 ∧
      sf.pc = pcAt ret ∧ sf.mem = sE.mem ∧ (∀ r, IsCalleeSaved r → sf.getReg r = s0.getReg r) ∧
      sf.getReg .x10 = sE.getReg .x10 ∧ sf.getReg .x11 = sE.getReg .x11 := by
  have hsb := mem.hsb_lt
  have hstk : BufOk regions image (sb + OFF_S0_STK + off) 7 false := by
    have h := (mem.sub_bufOk (byteOff := OFF_S0_STK + off) (words := 7)
      (by unfold OFF_S0_STK; omega) (by unfold OFF_S0_STK REGION_AB_BYTES; omega)).toRead
    rwa [← Nat.add_assoc] at h
  have hfl : ∀ t < 8, t < (s8Epi6 off).length := fun t ht => ht
  have ha_i : ∀ i < 7, BitVec.ofNat 64 (sb + OFF_S0_STK) + signExtend12 (BitVec.ofNat 12 (off + 8 * i)) =
      BitVec.ofNat 64 (sb + OFF_S0_STK + off + 8 * i) := fun i hi => by
    rw [s8m_sext12 (by omega), bv64_add]; congr 1; omega
  obtain ⟨e1, r1, hp1, hm1, hx1, hr1⟩ := step_ld_buf_ex (regions := regions) (i := 0) (fetch_of_slice hsl (k := 0) (hfl 0 (by decide)) hpc) hpc hstk (by decide) (by rw [hx18]; exact ha_i 0 (by decide)) (by decide)
  obtain ⟨e2, r2, hp2, hm2, hx23, hr2⟩ := step_ld_buf_ex (regions := regions) (i := 6) (fetch_of_slice hsl (k := 1) (hfl 1 (by decide)) hp1) hp1 hstk (by decide) (by rw [hr1 .x18 (by decide), hx18]; exact ha_i 6 (by decide)) (by decide)
  obtain ⟨e3, r3, hp3, hm3, hx22, hr3⟩ := step_ld_buf_ex (regions := regions) (i := 5) (fetch_of_slice hsl (k := 2) (hfl 2 (by decide)) hp2) hp2 hstk (by decide) (by rw [hr2 .x18 (by decide), hr1 .x18 (by decide), hx18]; exact ha_i 5 (by decide)) (by decide)
  obtain ⟨e4, r4, hp4, hm4, hx21, hr4⟩ := step_ld_buf_ex (regions := regions) (i := 4) (fetch_of_slice hsl (k := 3) (hfl 3 (by decide)) hp3) hp3 hstk (by decide) (by rw [hr3 .x18 (by decide), hr2 .x18 (by decide), hr1 .x18 (by decide), hx18]; exact ha_i 4 (by decide)) (by decide)
  obtain ⟨e5, r5, hp5, hm5, hx20, hr5⟩ := step_ld_buf_ex (regions := regions) (i := 3) (fetch_of_slice hsl (k := 4) (hfl 4 (by decide)) hp4) hp4 hstk (by decide) (by rw [hr4 .x18 (by decide), hr3 .x18 (by decide), hr2 .x18 (by decide), hr1 .x18 (by decide), hx18]; exact ha_i 3 (by decide)) (by decide)
  obtain ⟨e6, r6, hp6, hm6, hx19, hr6⟩ := step_ld_buf_ex (regions := regions) (i := 2) (fetch_of_slice hsl (k := 5) (hfl 5 (by decide)) hp5) hp5 hstk (by decide) (by rw [hr5 .x18 (by decide), hr4 .x18 (by decide), hr3 .x18 (by decide), hr2 .x18 (by decide), hr1 .x18 (by decide), hx18]; exact ha_i 2 (by decide)) (by decide)
  obtain ⟨e7, r7, hp7, hm7, hx18', hr7⟩ := step_ld_buf_ex (regions := regions) (i := 1) (fetch_of_slice hsl (k := 6) (hfl 6 (by decide)) hp6) hp6 hstk (by decide) (by rw [hr6 .x18 (by decide), hr5 .x18 (by decide), hr4 .x18 (by decide), hr3 .x18 (by decide), hr2 .x18 (by decide), hr1 .x18 (by decide), hx18]; exact ha_i 1 (by decide)) (by decide)
  have hx1_e7 : e7.getReg .x1 = pcAt ret := by
    rw [hr7 .x1 (by decide), hr6 .x1 (by decide), hr5 .x1 (by decide), hr4 .x1 (by decide), hr3 .x1 (by decide), hr2 .x1 (by decide), hx1, hsave 0 (by decide)]; rfl
  obtain ⟨sf, rf, hpf, hmf, hrf⟩ := step_ret_ex (regions := regions) (fetch_of_slice hsl (k := 7) (hfl 7 (by decide)) hp7) hp7 hx1_e7 hret
  refine ⟨sf, ((((((r1.thenDo r2).thenDo r3).thenDo r4).thenDo r5).thenDo r6).thenDo r7).thenDo rf,
    hpf, hmf.trans (hm7.trans (hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1)))))), fun r hr => ?_,
    (hrf .x10).trans ((hr7 .x10 (by decide)).trans ((hr6 .x10 (by decide)).trans ((hr5 .x10 (by decide)).trans ((hr4 .x10 (by decide)).trans ((hr3 .x10 (by decide)).trans ((hr2 .x10 (by decide)).trans (hr1 .x10 (by decide)))))))),
    (hrf .x11).trans ((hr7 .x11 (by decide)).trans ((hr6 .x11 (by decide)).trans ((hr5 .x11 (by decide)).trans ((hr4 .x11 (by decide)).trans ((hr3 .x11 (by decide)).trans ((hr2 .x11 (by decide)).trans (hr1 .x11 (by decide))))))))⟩
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [hrf .x1, hx1_e7, hra]
  · exact (hrf .x8).trans ((hr7 .x8 (by decide)).trans ((hr6 .x8 (by decide)).trans ((hr5 .x8 (by decide)).trans ((hr4 .x8 (by decide)).trans ((hr3 .x8 (by decide)).trans ((hr2 .x8 (by decide)).trans ((hr1 .x8 (by decide)).trans (hcs_oth .x8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)))))))))
  · exact (hrf .x9).trans ((hr7 .x9 (by decide)).trans ((hr6 .x9 (by decide)).trans ((hr5 .x9 (by decide)).trans ((hr4 .x9 (by decide)).trans ((hr3 .x9 (by decide)).trans ((hr2 .x9 (by decide)).trans ((hr1 .x9 (by decide)).trans (hcs_oth .x9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)))))))))
  · rw [hrf .x18, hx18']; have : ∀ a, rdW e6 a = rdW sE a := fun a => by unfold rdW MachineState.getMem; rw [hm6, hm5, hm4, hm3, hm2, hm1]
    rw [this, hsave 1 (by decide)]; rfl
  · rw [hrf .x19, hr7 .x19 (by decide), hx19]; have : ∀ a, rdW e5 a = rdW sE a := fun a => by unfold rdW MachineState.getMem; rw [hm5, hm4, hm3, hm2, hm1]
    rw [this, hsave 2 (by decide)]; rfl
  · rw [hrf .x20, hr7 .x20 (by decide), hr6 .x20 (by decide), hx20]; have : ∀ a, rdW e4 a = rdW sE a := fun a => by unfold rdW MachineState.getMem; rw [hm4, hm3, hm2, hm1]
    rw [this, hsave 3 (by decide)]; rfl
  · rw [hrf .x21, hr7 .x21 (by decide), hr6 .x21 (by decide), hr5 .x21 (by decide), hx21]; have : ∀ a, rdW e3 a = rdW sE a := fun a => by unfold rdW MachineState.getMem; rw [hm3, hm2, hm1]
    rw [this, hsave 4 (by decide)]; rfl
  · rw [hrf .x22, hr7 .x22 (by decide), hr6 .x22 (by decide), hr5 .x22 (by decide), hr4 .x22 (by decide), hx22]; have : ∀ a, rdW e2 a = rdW sE a := fun a => by unfold rdW MachineState.getMem; rw [hm2, hm1]
    rw [this, hsave 5 (by decide)]; rfl
  · rw [hrf .x23, hr7 .x23 (by decide), hr6 .x23 (by decide), hr5 .x23 (by decide), hr4 .x23 (by decide), hr3 .x23 (by decide), hx23]; have : ∀ a, rdW e1 a = rdW sE a := fun a => by unfold rdW MachineState.getMem; rw [hm1]
    rw [this, hsave 6 (by decide)]; rfl
  · exact (hrf .x24).trans ((hr7 .x24 (by decide)).trans ((hr6 .x24 (by decide)).trans ((hr5 .x24 (by decide)).trans ((hr4 .x24 (by decide)).trans ((hr3 .x24 (by decide)).trans ((hr2 .x24 (by decide)).trans ((hr1 .x24 (by decide)).trans (hcs_oth .x24 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)))))))))
  · exact (hrf .x25).trans ((hr7 .x25 (by decide)).trans ((hr6 .x25 (by decide)).trans ((hr5 .x25 (by decide)).trans ((hr4 .x25 (by decide)).trans ((hr3 .x25 (by decide)).trans ((hr2 .x25 (by decide)).trans ((hr1 .x25 (by decide)).trans (hcs_oth .x25 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)))))))))
  · exact (hrf .x26).trans ((hr7 .x26 (by decide)).trans ((hr6 .x26 (by decide)).trans ((hr5 .x26 (by decide)).trans ((hr4 .x26 (by decide)).trans ((hr3 .x26 (by decide)).trans ((hr2 .x26 (by decide)).trans ((hr1 .x26 (by decide)).trans (hcs_oth .x26 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)))))))))
  · exact (hrf .x27).trans ((hr7 .x27 (by decide)).trans ((hr6 .x27 (by decide)).trans ((hr5 .x27 (by decide)).trans ((hr4 .x27 (by decide)).trans ((hr3 .x27 (by decide)).trans ((hr2 .x27 (by decide)).trans ((hr1 .x27 (by decide)).trans (hcs_oth .x27 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)))))))))

theorem s8Epi6_spec {regions : MemoryRegions} {image : Image}
    {base sb off ret : Nat} {s0 sE : State}
    (hsl : SliceAt image base (s8Epi6 off)) (mem : Step0Mem regions image sb)
    (hoff8 : off % 8 = 0) (hoff_hi : off + 56 ≤ 2048) (hret : 0x1000 + 4 * ret < 2 ^ 64)
    (hpc : sE.pc = pcAt base) (hx18 : sE.getReg .x18 = BitVec.ofNat 64 (sb + OFF_S0_STK))
    (hsave : ∀ i < 7, rdW sE (sb + OFF_S0_STK + off + 8 * i) =
      match i with | 0 => pcAt ret | 1 => s0.getReg .x18 | 2 => s0.getReg .x19
                   | 3 => s0.getReg .x20 | 4 => s0.getReg .x21 | 5 => s0.getReg .x22 | _ => s0.getReg .x23)
    (hcs_oth : ∀ r, IsCalleeSaved r → r ≠ .x1 → r ≠ .x18 → r ≠ .x19 → r ≠ .x20 → r ≠ .x21 → r ≠ .x22 → r ≠ .x23 →
      sE.getReg r = s0.getReg r) (hra : s0.getReg .x1 = pcAt ret) :
    ∃ sf : State, GuardedRuns regions image sE sf 8 8 ∧
      sf.pc = pcAt ret ∧ sf.mem = sE.mem ∧ (∀ r, IsCalleeSaved r → sf.getReg r = s0.getReg r) := by
  obtain ⟨sf, r, hpc, hm, hcs, _, _⟩ := s8Epi6_spec_ret2 hsl mem hoff8 hoff_hi hret hpc hx18 hsave hcs_oth hra
  exact ⟨sf, r, hpc, hm, hcs⟩

-- =====================================================================
-- Section 2: `fpSizeRedRngCode` (46 instrs, 1-Pass SizeReduce on `[lo, hi)`)
-- =====================================================================

/-- Relocatable 1-pass `SizeReduce` on `[lo, hi)` (`46` instrs, save frame `[256..312)`):
for `i = lo .. hi - 1`, runs `fpCholRow(mode=0) + fpSizeRed(trackPsi=0)` (when `i ≠ 0`),
then `fpCholRow(mode=1) + fpStoreRow` — preserving EVERY `gsSq(i)` while refreshing `MU` & `D`!
Args: `x10 = sb`, `x11 = k`, `x12 = lo`, `x13 = hi`, `x1 = pcAt ret`. Preserves ALL `IsCalleeSaved`. -/
def fpSizeRedRngCode (myBase : Nat) (L : Step0LLLBases) : List Instruction :=
  s8Pro6 256 ++
  [ .base (.BGEU .x21 .x22 (relBranchOff 14 38))                   -- 14: if i >= hi goto 38
  , .base (.BEQ  .x21 .x0  (relBranchOff 15 27))                   -- 15: if i == 0 goto 27
  , .base (.ADDI .x10 .x19 (0 : BitVec 12))                        -- 16
  , .base (.ADDI .x11 .x20 (0 : BitVec 12))                        -- 17
  , .base (.ADDI .x12 .x21 (0 : BitVec 12))                        -- 18
  , .base (.ADDI .x13 .x0  (0 : BitVec 12))                        -- 19
  , .base (.ADDI .x14 .x0  (0 : BitVec 12))                        -- 20
  , .base (.JAL  .x1  (relJalOff (myBase + 21) L.bChol))           -- 21: fpCholRow(0)
  , .base (.ADDI .x10 .x19 (0 : BitVec 12))                        -- 22
  , .base (.ADDI .x11 .x20 (0 : BitVec 12))                        -- 23
  , .base (.ADDI .x12 .x21 (0 : BitVec 12))                        -- 24
  , .base (.ADDI .x13 .x0  (0 : BitVec 12))                        -- 25
  , .base (.JAL  .x1  (relJalOff (myBase + 26) L.bSizeRed))        -- 26: fpSizeRed
  , .base (.ADDI .x10 .x19 (0 : BitVec 12))                        -- 27
  , .base (.ADDI .x11 .x20 (0 : BitVec 12))                        -- 28
  , .base (.ADDI .x12 .x21 (0 : BitVec 12))                        -- 29
  , .base (.ADDI .x13 .x0  (1 : BitVec 12))                        -- 30
  , .base (.ADDI .x14 .x0  (0 : BitVec 12))                        -- 31
  , .base (.JAL  .x1  (relJalOff (myBase + 32) L.bChol))           -- 32: fpCholRow(1)
  , .base (.ADDI .x10 .x19 (0 : BitVec 12))                        -- 33
  , .base (.ADDI .x11 .x21 (0 : BitVec 12))                        -- 34
  , .base (.JAL  .x1  (relJalOff (myBase + 35) L.bStore))          -- 35: fpStoreRow
  , .base (.ADDI .x21 .x21 (1 : BitVec 12))                        -- 36: i += 1
  , .base (.JAL  .x0  (relJalOff 37 14))                           -- 37: goto 14
  ] ++ s8Epi6 256

theorem fpSizeRedRngCode_length (myBase : Nat) (L : Step0LLLBases) :
    (fpSizeRedRngCode myBase L).length = 46 := rfl

/-- Writable region of `fpSizeRedRngCode`: save frame `[256..312)` + `CholMod` + `SizeRedMod`/`StoreRowMod` on `[lo, hi)`. -/
def SizeRedRngMod (sb k lo hi a : Nat) : Prop :=
  InRange a (sb + OFF_S0_STK + 256) (sb + OFF_S0_STK + 312) ∨
  CholMod sb a ∨
  (∃ i, lo ≤ i ∧ i < hi ∧ (SizeRedMod sb k i 0 a ∨ StoreRowMod sb i a))

/-- Parametric row-by-row contract for `fpSizeRedRngCode`. -/
structure SizeRedRngContract (sb k lo hi : Nat) where
  Inv : Nat → State → Prop
  inv_mem : ∀ i s1 s2, s1.mem = s2.mem → Inv i s1 → Inv i s2
  step_row : ∀ i s, lo ≤ i → i < hi → Inv i s →
    ∃ (G0 MU0 : Nat → Nat → Int) (D0 : Nat → Int)
      (Bmat : Nat → Nat → Int) (sr0 : SRState) (G1 : Nat → Nat → Int),
      -- Unreduced Cholesky (used when i ≠ 0)
      (i ≠ 0 →
        (∀ j < i, G0 i j = rowGram4 s (bEntryAddr sb k i 0) (bEntryAddr sb k j 0) k * (2 : Int) ^ 384) ∧
        (∀ a < i, ∀ b < a, getS s (muTriAddr sb a b) 7 = MU0 a b) ∧
        (∀ j < i, getS s (dEntryAddr sb j) 14 = D0 j) ∧
        (∀ j < i, 0 < D0 j) ∧
        (∀ j < i, -(2 ^ 895 : Int) ≤ G0 i j ∧ G0 i j < 2 ^ 895) ∧
        (∀ j < i, ∀ l < j,
          let trm := (MU0 j l * fpCholRShift G0 MU0 D0 i l) / (2 : Int) ^ FP_P;
          -(2 ^ 895 : Int) ≤ trm ∧ trm < 2 ^ 895) ∧
        (∀ j < i, ∀ l ≤ j, -(2 ^ 895 : Int) ≤ fpCholPart G0 MU0 D0 i j l ∧ fpCholPart G0 MU0 D0 i j l < 2 ^ 895) ∧
        (∀ j < i, -(2 ^ 895 : Int) ≤ fpCholMUShift G0 MU0 D0 i j ∧ fpCholMUShift G0 MU0 D0 i j < 2 ^ 895) ∧
        -- SizeRed fit
        (∀ r ≤ i, ∀ c < k, getS s (bEntryAddr sb k r c) 4 = Bmat r c) ∧
        (∀ c < k, sr0.row c = getS s (bEntryAddr sb k i c) 4) ∧
        (∀ l < i, sr0.muRow l = fpCholMUShift G0 MU0 D0 i l) ∧
        SRLoopFit Bmat MU0 (fun _ => 0) 0 0 k i sr0 ∧
        (let srf := srLoopFn Bmat MU0 (fun _ => 0) 0 0 i sr0;
          ∀ c < k, -(2 ^ 255 : Int) ≤ srf.row c ∧ srf.row c < 2 ^ 255)) ∧
      -- Post-SR (or i = 0) Cholesky + StoreRow fit
      (∀ s_sr : State,
        (i = 0 → s_sr.mem = s.mem) →
        (i ≠ 0 →
          MemExcept s s_sr (fun a => CholMod sb a ∨ SizeRedMod sb k i 0 a) ∧
          (∀ c < k, getS s_sr (bEntryAddr sb k i c) 4 = (srLoopFn Bmat MU0 (fun _ => 0) 0 0 i sr0).row c)) →
        (∀ j < i + 1, G1 i j = rowGram4 s_sr (bEntryAddr sb k i 0) (bEntryAddr sb k j 0) k * (2 : Int) ^ 384) ∧
        (∀ a < i, ∀ b < a, getS s_sr (muTriAddr sb a b) 7 = MU0 a b) ∧
        (∀ j < i, getS s_sr (dEntryAddr sb j) 14 = D0 j) ∧
        (∀ j < i, 0 < D0 j) ∧
        (∀ j < i + 1, -(2 ^ 895 : Int) ≤ G1 i j ∧ G1 i j < 2 ^ 895) ∧
        (∀ j < i + 1, ∀ l < j,
          let fac := if j < i then MU0 j l else fpCholMUShift G1 MU0 D0 i l;
          let trm := (fac * fpCholRShift G1 MU0 D0 i l) / (2 : Int) ^ FP_P;
          -(2 ^ 895 : Int) ≤ trm ∧ trm < 2 ^ 895) ∧
        (∀ j < i + 1, ∀ l ≤ j, -(2 ^ 895 : Int) ≤ fpCholPart G1 MU0 D0 i j l ∧ fpCholPart G1 MU0 D0 i j l < 2 ^ 895) ∧
        (∀ j < i, -(2 ^ 447 : Int) ≤ fpCholMUShift G1 MU0 D0 i j ∧ fpCholMUShift G1 MU0 D0 i j < 2 ^ 447) ∧
        (∀ s_end : State,
          MemExcept s_sr s_end (fun a => CholMod sb a ∨ StoreRowMod sb i a) →
          (∀ j < i, getS s_end (muTriAddr sb i j) 7 = fpCholMUShift G1 MU0 D0 i j) →
          getS s_end (dEntryAddr sb i) 14 = fpCholRShift G1 MU0 D0 i i →
          Inv (i + 1) s_end))

/-- **Verified Specification of `fpSizeRedRngCode` (`46` instrs):** -/
theorem fpSizeRedRng_spec {regions : MemoryRegions} {image : Image}
    {myBase sb k lo hi ret : Nat} {L : Step0LLLBases} {s0 : State}
    (hslice : SliceAt image myBase (fpSizeRedRngCode myBase L))
    (hL : L.SlicesOk image) (hmy : myBase + 46 < 2 ^ 17)
    (mem : Step0Mem regions image sb)
    (hk1 : 1 ≤ k) (hk65 : k ≤ 65) (hlo_hi : lo ≤ hi) (hhi65 : hi ≤ 65)
    (hret : 0x1000 + 4 * ret < 2 ^ 64)
    (C : SizeRedRngContract sb k lo hi)
    (hInv0 : ∀ s1, MemExcept s0 s1 (fun a => InRange a (sb + OFF_S0_STK + 256) (sb + OFF_S0_STK + 312)) → C.Inv lo s1)
    (hpc : s0.pc = pcAt myBase) (hra : s0.getReg .x1 = pcAt ret)
    (hx10 : s0.getReg .x10 = BitVec.ofNat 64 sb) (hx11 : s0.getReg .x11 = BitVec.ofNat 64 k)
    (hx12 : s0.getReg .x12 = BitVec.ofNat 64 lo) (hx13 : s0.getReg .x13 = BitVec.ofNat 64 hi) :
    ∃ sf : State, GuardedRunsLe regions image s0 sf ((hi - lo) * SR_RNG_ROW_CYC + 50) ((hi - lo) * SR_RNG_ROW_CYC + 50) ∧
      sf.pc = pcAt ret ∧
      MemExcept s0 sf (SizeRedRngMod sb k lo hi) ∧
      (∀ r, IsCalleeSaved r → sf.getReg r = s0.getReg r) ∧
      C.Inv hi sf := by
  have hsb := mem.hsb_lt
  have hfl : ∀ t < 46, t < (fpSizeRedRngCode myBase L).length := fun t ht => by rw [fpSizeRedRngCode_length]; exact ht
  have hsl_pro : SliceAt image myBase (s8Pro6 256) :=
    hslice.of_subslice_eq (off := 0) (by rw [fpSizeRedRngCode_length]; decide) rfl
  have hsl_epi : SliceAt image (myBase + 38) (s8Epi6 256) :=
    hslice.of_subslice_eq (off := 38) (by rw [fpSizeRedRngCode_length]; decide) rfl
  obtain ⟨s1, r1, hp1, hm1, h18_1, h19_1, h20_1, h21_1, h22_1, hcs1, hsave1⟩ :=
    s8Pro6_spec hsl_pro mem (by decide) (by decide) hpc hra hx10 hx11 hx12 hx13
  have hloop : ∀ d ≤ hi - lo, ∃ st : State, GuardedRunsLe regions image s1 st (d * SR_RNG_ROW_CYC) (d * SR_RNG_ROW_CYC) ∧
      st.pc = pcAt (myBase + 14) ∧
      st.getReg .x18 = BitVec.ofNat 64 (sb + OFF_S0_STK) ∧ st.getReg .x19 = BitVec.ofNat 64 sb ∧
      st.getReg .x20 = BitVec.ofNat 64 k ∧ st.getReg .x21 = BitVec.ofNat 64 (lo + d) ∧
      st.getReg .x22 = BitVec.ofNat 64 hi ∧
      (∀ r, IsCalleeSaved r → r ≠ .x1 → r ≠ .x18 → r ≠ .x19 → r ≠ .x20 → r ≠ .x21 → r ≠ .x22 → r ≠ .x23 →
        st.getReg r = s0.getReg r) ∧
      MemExcept s1 st (fun a => CholMod sb a ∨ ∃ i, lo ≤ i ∧ i < lo + d ∧ (SizeRedMod sb k i 0 a ∨ StoreRowMod sb i a)) ∧
      C.Inv (lo + d) st := by
    intro d
    induction d with
    | zero =>
      intro _; refine ⟨s1, GuardedRunsLe.zero _ _ _, hp1, h18_1, h19_1, h20_1,
        by rw [Nat.add_zero]; exact h21_1, h22_1, hcs1, MemExcept.refl _ _, by rw [Nat.add_zero]; exact hInv0 s1 hm1⟩
    | succ d ih =>
      intro hd
      obtain ⟨st, rt, hpt, h18t, h19t, h20t, h21t, h22t, hcst, hmt, hInvt⟩ := ih (by omega)
      set i := lo + d
      have hilt : (st.getReg .x21).toNat < (st.getReg .x22).toNat := by
        rw [h21t, h22t, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]; omega
      obtain ⟨a0, ra0, hpa0, hma0, hra0⟩ := step_bgeu_nt_ex (regions := regions) (fetch_of_slice hslice (k := 14) (hfl 14 (by decide)) hpt) hpt hilt
      obtain ⟨G0, MU0, D0, Bmat, sr0, G1, hpre_nz, hpost_sr⟩ := C.step_row i st (by omega) (by omega) hInvt
      -- Branch on i == 0 (pc 15 -> 27)
      have hsr_phase : ∃ s_sr : State, GuardedRunsLe regions image a0 s_sr 284000000 284000000 ∧
          s_sr.pc = pcAt (myBase + 27) ∧
          (∀ r, IsCalleeSaved r → r ≠ .x1 → s_sr.getReg r = st.getReg r) ∧
          (i = 0 → s_sr.mem = st.mem) ∧
          (i ≠ 0 → MemExcept st s_sr (fun a => CholMod sb a ∨ SizeRedMod sb k i 0 a) ∧
            ∀ c < k, getS s_sr (bEntryAddr sb k i c) 4 = (srLoopFn Bmat MU0 (fun _ => 0) 0 0 i sr0).row c) := by
        by_cases hi0 : i = 0
        · obtain ⟨b0, rb0, hpb0, hmb0, hrb0⟩ := step_beq_taken_ex (regions := regions)
            (fetch_of_slice hslice (k := 15) (hfl 15 (by decide)) hpa0) hpa0
            (by rw [hra0 .x21, h21t, hi0, getReg_x0])
            (s8m_pcAt_br myBase (fromIdx := 15) (toIdx := 27) (by decide) (by decide))
          exact ⟨b0, (GuardedRunsLe.of_exact rb0).mono (by omega) (by omega), hpb0,
            fun r _ _ => (hrb0 r).trans (hra0 r), fun _ => hmb0.trans hma0, fun hne => absurd hi0 hne⟩
        · have hne0 : a0.getReg .x21 ≠ a0.getReg .x0 := by
            rw [hra0 .x21, h21t, getReg_x0]; intro h
            have h1 := congrArg BitVec.toNat h; rw [bv64_toNat_eq (by omega), show (0#64).toNat = 0 from rfl] at h1; omega
          obtain ⟨hG0, hMU0, hD0, hDp0, hGf0, hTf0, hPf0, hMf0, hBm0, hsr0_r, hsr0_m, hsrfit⟩ := hpre_nz hi0
          obtain ⟨b0, rb0, hpb0, hmb0, hrb0⟩ := step_beq_nt_ex (regions := regions) (fetch_of_slice hslice (k := 15) (hfl 15 (by decide)) hpa0) hpa0 hne0
          obtain ⟨b1, rb1, hpb1, hmb1, hx10_b1, hrb1⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 16) (hfl 16 (by decide)) hpb0) hpb0 (by decide)
          obtain ⟨b2, rb2, hpb2, hmb2, hx11_b2, hrb2⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 17) (hfl 17 (by decide)) hpb1) hpb1 (by decide)
          obtain ⟨b3, rb3, hpb3, hmb3, hx12_b3, hrb3⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 18) (hfl 18 (by decide)) hpb2) hpb2 (by decide)
          obtain ⟨b4, rb4, hpb4, hmb4, hx13_b4, hrb4⟩ := step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 19) (hfl 19 (by decide)) hpb3) hpb3 (by decide)
          obtain ⟨b5, rb5, hpb5, hmb5, hx14_b5, hrb5⟩ := step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 20) (hfl 20 (by decide)) hpb4) hpb4 (by decide)
          obtain ⟨b6, rb6, hpb6, hmb6, hx1_b6, hrb6⟩ := step_jal_ex (regions := regions) (fetch_of_slice hslice (k := 21) (hfl 21 (by decide)) hpb5) hpb5
            (pcAt_jl_small (by omega) (by have := hL.hbChol; omega)) (by decide)
          have hmb6_t : b6.mem = st.mem := hmb6.trans (hmb5.trans (hmb4.trans (hmb3.trans (hmb2.trans (hmb1.trans (hmb0.trans hma0))))))
          have hcs_b6 : ∀ r, IsCalleeSaved r → r ≠ .x1 → b6.getReg r = st.getReg r := fun r hr h1 =>
            (hrb6 r h1).trans ((hrb5 r (s8m_cs_ne hr).2.2.2.2.2.1).trans ((hrb4 r (s8m_cs_ne hr).2.2.2.2.1).trans
              ((hrb3 r (s8m_cs_ne hr).2.2.2.1).trans ((hrb2 r (s8m_cs_ne hr).2.2.1).trans ((hrb1 r (s8m_cs_ne hr).2.1).trans ((hrb0 r).trans (hra0 r)))))))
          obtain ⟨sC0, rC0, hpC0, hmC0, hcsC0, _, hMUC0⟩ := fpCholRow_spec (mode := 0) (sh2 := 0) (ret := myBase + 22)
            hL.hChol hL.hGram hL.hB hL.hbChol hL.hbGram mem hk1 hk65 (by omega) (by decide) (by omega) (by decide)
            (ret_lt_pow64_of_small (by omega)) G0 MU0 D0
            (fun j hj => by
              have : rowGram4 b6 (bEntryAddr sb k i 0) (bEntryAddr sb k j 0) k = rowGram4 st (bEntryAddr sb k i 0) (bEntryAddr sb k j 0) k := by
                unfold rowGram4; refine Finset.sum_congr rfl fun c _ => ?_
                congr 1 <;> exact getS_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmb6_t]
              rw [this]; exact hG0 j hj)
            (fun a ha b hb => (getS_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmb6_t]).trans (hMU0 a ha b hb))
            (fun j hj => (getS_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmb6_t]).trans (hD0 j hj))
            hDp0 hGf0 (fun j hj l hl => by
              have hji : j < i := Nat.add_zero i ▸ hj
              simp only [hji, ↓reduceIte]; exact hTf0 j hji l hl) hPf0 hMf0 hpb6 hx1_b6
            (by rw [hrb6 .x10 (by decide), hrb5 .x10 (by decide), hrb4 .x10 (by decide), hrb3 .x10 (by decide), hrb2 .x10 (by decide), hx10_b1, hrb0 .x19, hra0 .x19, h19t])
            (by rw [hrb6 .x11 (by decide), hrb5 .x11 (by decide), hrb4 .x11 (by decide), hrb3 .x11 (by decide), hx11_b2, hrb1 .x20 (by decide), hrb0 .x20, hra0 .x20, h20t])
            (by rw [hrb6 .x12 (by decide), hrb5 .x12 (by decide), hrb4 .x12 (by decide), hx12_b3, hrb2 .x21 (by decide), hrb1 .x21 (by decide), hrb0 .x21, hra0 .x21, h21t])
            (by rw [hrb6 .x13 (by decide), hrb5 .x13 (by decide), hx13_b4]; decide)
            (by rw [hrb6 .x14 (by decide), hx14_b5]; decide)
          have hcs_C0 : ∀ r, IsCalleeSaved r → r ≠ .x1 → sC0.getReg r = st.getReg r := fun r hr h1 => (hcsC0 r hr).trans (hcs_b6 r hr h1)
          obtain ⟨c1, rc1, hpc1, hmc1, hx10_c1, hrc1⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 22) (hfl 22 (by decide)) hpC0) hpC0 (by decide)
          obtain ⟨c2, rc2, hpc2, hmc2, hx11_c2, hrc2⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 23) (hfl 23 (by decide)) hpc1) hpc1 (by decide)
          obtain ⟨c3, rc3, hpc3, hmc3, hx12_c3, hrc3⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 24) (hfl 24 (by decide)) hpc2) hpc2 (by decide)
          obtain ⟨c4, rc4, hpc4, hmc4, hx13_c4, hrc4⟩ := step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 25) (hfl 25 (by decide)) hpc3) hpc3 (by decide)
          obtain ⟨c5, rc5, hpc5, hmc5, hx1_c5, hrc5⟩ := step_jal_ex (regions := regions) (fetch_of_slice hslice (k := 26) (hfl 26 (by decide)) hpc4) hpc4
            (pcAt_jl_small (by omega) (by have := hL.hbSR; omega)) (by decide)
          have hmc5_C0 : c5.mem = sC0.mem := hmc5.trans (hmc4.trans (hmc3.trans (hmc2.trans hmc1)))
          have hcs_c5 : ∀ r, IsCalleeSaved r → r ≠ .x1 → c5.getReg r = st.getReg r := fun r hr h1 =>
            (hrc5 r h1).trans ((hrc4 r (s8m_cs_ne hr).2.2.2.2.1).trans ((hrc3 r (s8m_cs_ne hr).2.2.2.1).trans
              ((hrc2 r (s8m_cs_ne hr).2.2.1).trans ((hrc1 r (s8m_cs_ne hr).2.1).trans (hcs_C0 r hr h1)))))
          have hB_c5 : ∀ r < 65, ∀ c < k, getS c5 (bEntryAddr sb k r c) 4 = getS st (bEntryAddr sb k r c) 4 := fun r hr c hc =>
            getS_congr fun w hw => by
              have h1 : rdW c5 (bEntryAddr sb k r c + 8 * w) = rdW sC0 (bEntryAddr sb k r c + 8 * w) := by unfold rdW MachineState.getMem; rw [hmc5_C0]
              have hmul : r * k + c < 65 * 65 := by have := Nat.mul_le_mul (show r ≤ 64 by omega) hk65; omega
              rw [h1, hmC0.rdW_eq (by unfold bEntryAddr OFF_PB0; omega) (by unfold CholMod bEntryAddr OFF_PB0 OFF_R_ROW OFF_MU OFF_DIVTMP; omega)]
              unfold rdW MachineState.getMem; rw [hmb6_t]
          obtain ⟨sSR, rSR, hpSR, hmSR, hcsSR, hBSR, _⟩ := fpSizeRed_spec (trackPsi := 0) (ret := myBase + 27)
            hL.hSizeRed hL.hPsi hL.hB hL.hbSR hL.hbPsi mem hk1 hk65 (by omega) (by omega) (by decide)
            (ret_lt_pow64_of_small (by omega)) Bmat MU0 (fun _ => 0) 0
            (fun r hr c hc => (hB_c5 r (by omega) c hc).trans (hBm0 r hr c hc))
            (fun r hr l hl => (getS_congr fun w hw => by
              have h1 : rdW c5 (muTriAddr sb r l + 8 * w) = rdW sC0 (muTriAddr sb r l + 8 * w) := by unfold rdW MachineState.getMem; rw [hmc5_C0]
              have htri : r * (r - 1) ≤ 64 * 63 := Nat.mul_le_mul (by omega) (by omega)
              rw [h1, hmC0.rdW_eq (by unfold muTriAddr OFF_MU; omega) (by unfold CholMod muTriAddr OFF_MU OFF_R_ROW OFF_DIVTMP; omega)]
              unfold rdW MachineState.getMem; rw [hmb6_t]).trans (hMU0 r hr l hl))
            (fun h => absurd rfl h) sr0
            (fun c hc => (hsr0_r c hc).trans (hBm0 i le_rfl c hc))
            (fun l hl => (hsr0_m l hl).trans ((hMUC0 l hl).symm.trans (getS_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmc5_C0]).symm))
            (fun h => absurd rfl h) hsrfit.1 hsrfit.2 hpc5 hx1_c5
            (by rw [hrc5 .x10 (by decide), hrc4 .x10 (by decide), hrc3 .x10 (by decide), hrc2 .x10 (by decide), hx10_c1, hcs_C0 .x19 (by decide) (by decide), h19t])
            (by rw [hrc5 .x11 (by decide), hrc4 .x11 (by decide), hrc3 .x11 (by decide), hx11_c2, hrc1 .x20 (by decide), hcs_C0 .x20 (by decide) (by decide), h20t])
            (by rw [hrc5 .x12 (by decide), hrc4 .x12 (by decide), hx12_c3, hrc2 .x21 (by decide), hrc1 .x21 (by decide), hcs_C0 .x21 (by decide) (by decide), h21t])
            (by rw [hrc5 .x13 (by decide), hx13_c4]; decide)
          have rB := (((((rb0.thenDo rb1).thenDo rb2).thenDo rb3).thenDo rb4).thenDo rb5).thenDo rb6
          have rC := (((rc1.thenDo rc2).thenDo rc3).thenDo rc4).thenDo rc5
          have rtot' := (((GuardedRunsLe.of_exact rB).thenDo rC0).thenDo (GuardedRunsLe.of_exact rC)).thenDo rSR
          have hcy' : 7 + (4000000 * (i + 0) + 100) + 5 + (i * (2000 * k + 2000 * i + 162000) + 150 * k + 250) ≤ 284000000 := by
            have : i * (2000 * k + 2000 * i + 162000) ≤ 64 * (2000 * 65 + 2000 * 64 + 162000) := Nat.mul_le_mul (by omega) (by omega)
            omega
          refine ⟨sSR, rtot'.mono hcy' hcy', hpSR,
            fun r hr h1 => (hcsSR r hr).trans (hcs_c5 r hr h1), fun h => absurd h hi0, fun _ => ⟨?_, hBSR⟩⟩
          intro a ha hn
          rw [hmSR.rdW_eq ha (fun h => hn (Or.inr h))]
          have h1 : rdW c5 a = rdW sC0 a := by unfold rdW MachineState.getMem; rw [hmc5_C0]
          rw [h1, hmC0.rdW_eq ha (fun h => hn (Or.inl h))]
          unfold rdW MachineState.getMem; rw [hmb6_t]
      obtain ⟨s_sr, r_sr, hp_sr, hcs_sr, hsr_eq0, hsr_nz⟩ := hsr_phase
      obtain ⟨hG1, hMU1, hD1, hDp1, hGf1, hTf1, hPf1, hMf1, hdone_row⟩ := hpost_sr s_sr hsr_eq0 hsr_nz
      -- Post-SR Cholesky (mode=1) [27..32] + StoreRow [33..35] + i+=1 & jump [36..37]
      obtain ⟨d1, rd1, hpd1, hmd1, hx10_d1, hrd1⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 27) (hfl 27 (by decide)) hp_sr) hp_sr (by decide)
      obtain ⟨d2, rd2, hpd2, hmd2, hx11_d2, hrd2⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 28) (hfl 28 (by decide)) hpd1) hpd1 (by decide)
      obtain ⟨d3, rd3, hpd3, hmd3, hx12_d3, hrd3⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 29) (hfl 29 (by decide)) hpd2) hpd2 (by decide)
      obtain ⟨d4, rd4, hpd4, hmd4, hx13_d4, hrd4⟩ := step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 30) (hfl 30 (by decide)) hpd3) hpd3 (by decide)
      obtain ⟨d5, rd5, hpd5, hmd5, hx14_d5, hrd5⟩ := step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 31) (hfl 31 (by decide)) hpd4) hpd4 (by decide)
      obtain ⟨d6, rd6, hpd6, hmd6, hx1_d6, hrd6⟩ := step_jal_ex (regions := regions) (fetch_of_slice hslice (k := 32) (hfl 32 (by decide)) hpd5) hpd5
        (pcAt_jl_small (by omega) (by have := hL.hbChol; omega)) (by decide)
      have hmd6_sr : d6.mem = s_sr.mem := hmd6.trans (hmd5.trans (hmd4.trans (hmd3.trans (hmd2.trans hmd1))))
      have hcs_d6 : ∀ r, IsCalleeSaved r → r ≠ .x1 → d6.getReg r = st.getReg r := fun r hr h1 =>
        (hrd6 r h1).trans ((hrd5 r (s8m_cs_ne hr).2.2.2.2.2.1).trans ((hrd4 r (s8m_cs_ne hr).2.2.2.2.1).trans
          ((hrd3 r (s8m_cs_ne hr).2.2.2.1).trans ((hrd2 r (s8m_cs_ne hr).2.2.1).trans ((hrd1 r (s8m_cs_ne hr).2.1).trans (hcs_sr r hr h1))))))
      obtain ⟨sC1, rC1, hpC1, hmC1, hcsC1, hRC1, hMUC1⟩ := fpCholRow_spec (mode := 1) (sh2 := 0) (ret := myBase + 33)
        hL.hChol hL.hGram hL.hB hL.hbChol hL.hbGram mem hk1 hk65 (by omega) (by decide) (by omega) (by decide)
        (ret_lt_pow64_of_small (by omega)) G1 MU0 D0
        (fun j hj => by
          have : rowGram4 d6 (bEntryAddr sb k i 0) (bEntryAddr sb k j 0) k = rowGram4 s_sr (bEntryAddr sb k i 0) (bEntryAddr sb k j 0) k := by
            unfold rowGram4; refine Finset.sum_congr rfl fun c _ => ?_
            congr 1 <;> exact getS_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmd6_sr]
          rw [this]; exact hG1 j hj)
        (fun a ha b hb => (getS_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmd6_sr]).trans (hMU1 a ha b hb))
        (fun j hj => (getS_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmd6_sr]).trans (hD1 j hj))
        hDp1 hGf1 hTf1 hPf1
        (fun j hj => by
          have hm := hMf1 j hj
          have hlt : (2 : Int) ^ 447 < (2 : Int) ^ 895 := pow_lt_pow_right₀ (by decide) (by decide)
          exact ⟨(neg_lt_neg hlt).le.trans hm.1, hm.2.trans hlt⟩)
        hpd6 hx1_d6
        (by rw [hrd6 .x10 (by decide), hrd5 .x10 (by decide), hrd4 .x10 (by decide), hrd3 .x10 (by decide), hrd2 .x10 (by decide), hx10_d1, hcs_sr .x19 (by decide) (by decide), h19t])
        (by rw [hrd6 .x11 (by decide), hrd5 .x11 (by decide), hrd4 .x11 (by decide), hrd3 .x11 (by decide), hx11_d2, hrd1 .x20 (by decide), hcs_sr .x20 (by decide) (by decide), h20t])
        (by rw [hrd6 .x12 (by decide), hrd5 .x12 (by decide), hrd4 .x12 (by decide), hx12_d3, hrd2 .x21 (by decide), hrd1 .x21 (by decide), hcs_sr .x21 (by decide) (by decide), h21t])
        (by rw [hrd6 .x13 (by decide), hrd5 .x13 (by decide), hx13_d4]; decide)
        (by rw [hrd6 .x14 (by decide), hx14_d5]; decide)
      have hcs_C1 : ∀ r, IsCalleeSaved r → r ≠ .x1 → sC1.getReg r = st.getReg r := fun r hr h1 => (hcsC1 r hr).trans (hcs_d6 r hr h1)
      obtain ⟨e1, re1, hpe1, hme1, hx10_e1, hre1⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 33) (hfl 33 (by decide)) hpC1) hpC1 (by decide)
      obtain ⟨e2, re2, hpe2, hme2, hx11_e2, hre2⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 34) (hfl 34 (by decide)) hpe1) hpe1 (by decide)
      obtain ⟨e3, re3, hpe3, hme3, hx1_e3, hre3⟩ := step_jal_ex (regions := regions) (fetch_of_slice hslice (k := 35) (hfl 35 (by decide)) hpe2) hpe2
        (pcAt_jl_small (by omega) (by have := hL.hbStore; omega)) (by decide)
      have hme3_C1 : e3.mem = sC1.mem := hme3.trans (hme2.trans hme1)
      have hcs_e3 : ∀ r, IsCalleeSaved r → r ≠ .x1 → e3.getReg r = st.getReg r := fun r hr h1 =>
        (hre3 r h1).trans ((hre2 r (s8m_cs_ne hr).2.2.1).trans ((hre1 r (s8m_cs_ne hr).2.1).trans (hcs_C1 r hr h1)))
      obtain ⟨sS, rS, hpS, hmS, hcsS, hMUS, hDS⟩ := fpStoreRow_spec (i := i) (ret := myBase + 36)
        hL.hStore hL.hB hL.hbStore mem (by omega) (ret_lt_pow64_of_small (by omega))
        (fun j hj => by
          have : getS e3 (muRowAddr sb j) 14 = fpCholMUShift G1 MU0 D0 i j :=
            (getS_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hme3_C1]).trans (hMUC1 j hj)
          rw [this]; exact hMf1 j hj)
        hpe3 hx1_e3
        (by rw [hre3 .x10 (by decide), hre2 .x10 (by decide), hx10_e1, hcs_C1 .x19 (by decide) (by decide), h19t])
        (by rw [hre3 .x11 (by decide), hx11_e2, hre1 .x21 (by decide), hcs_C1 .x21 (by decide) (by decide), h21t])
      obtain ⟨f1, rf1, hpf1, hmf1, hx21_f1, hrf1⟩ := step_addi_nat_ex (regions := regions) (off := 1)
        (fetch_of_slice hslice (k := 36) (hfl 36 (by decide)) hpS) hpS (by decide)
        ((hcsS .x21 (by decide)).trans ((hcs_e3 .x21 (by decide) (by decide)).trans h21t)) (by decide)
      obtain ⟨f2, rf2, hpf2, hmf2, hrf2⟩ := step_j_ex (regions := regions)
        (fetch_of_slice hslice (k := 37) (hfl 37 (by decide)) hpf1) hpf1
        (s8m_pcAt_jl myBase (fromIdx := 37) (toIdx := 14) (by decide) (by decide))
      have hmf2_S : f2.mem = sS.mem := hmf2.trans hmf1
      have hmem_f2_sr : MemExcept s_sr f2 (fun a => CholMod sb a ∨ StoreRowMod sb i a) := fun a ha hn => by
        have h1 : rdW f2 a = rdW sS a := by unfold rdW MachineState.getMem; rw [hmf2_S]
        have h2 : rdW e3 a = rdW sC1 a := by unfold rdW MachineState.getMem; rw [hme3_C1]
        have h3 : rdW d6 a = rdW s_sr a := by unfold rdW MachineState.getMem; rw [hmd6_sr]
        rw [h1, hmS.rdW_eq ha (fun h => hn (Or.inr h)), h2, hmC1.rdW_eq ha (fun h => hn (Or.inl h)), h3]
      have hInv_f2 : C.Inv (lo + (d + 1)) f2 := by
        rw [show lo + (d + 1) = i + 1 by omega]
        refine hdone_row f2 hmem_f2_sr
          (fun j hj => (getS_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmf2_S]).trans
            ((hMUS j hj).trans ((getS_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hme3_C1]).trans (hMUC1 j hj))))
          ((getS_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmf2_S]).trans
            (hDS.trans ((getS_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hme3_C1]).trans (hRC1 i (by omega)))))
      have hcs_f2 : ∀ r, IsCalleeSaved r → r ≠ .x1 → r ≠ .x21 → f2.getReg r = st.getReg r := fun r hr h1 h21 =>
        (hrf2 r).trans ((hrf1 r h21).trans ((hcsS r hr).trans (hcs_e3 r hr h1)))
      have rD := (((((rd1.thenDo rd2).thenDo rd3).thenDo rd4).thenDo rd5).thenDo rd6)
      have rE := ((re1.thenDo re2).thenDo re3)
      have rF := (rf1.thenDo rf2)
      have rstep := ((((((GuardedRunsLe.of_exact ra0).thenDo r_sr).thenDo (GuardedRunsLe.of_exact rD)).thenDo rC1).thenDo
        (GuardedRunsLe.of_exact rE)).thenDo rS).thenDo (GuardedRunsLe.of_exact rF)
      have hcy : 1 + 284000000 + 6 + (4000000 * (i + 1) + 100) + 3 + (80 * i + 180) + 2 ≤ SR_RNG_ROW_CYC := by
        unfold SR_RNG_ROW_CYC; clear * - hhi65 hd; omega
      have hcy_tot : d * SR_RNG_ROW_CYC + (1 + 284000000 + 6 + (4000000 * (i + 1) + 100) + 3 + (80 * i + 180) + 2) ≤ (d + 1) * SR_RNG_ROW_CYC := by
        rw [Nat.add_mul, Nat.one_mul]; exact Nat.add_le_add_left hcy _
      refine ⟨f2, (rt.thenDo rstep).mono hcy_tot hcy_tot, hpf2,
        (hcs_f2 .x18 (by decide) (by decide) (by decide)).trans h18t,
        (hcs_f2 .x19 (by decide) (by decide) (by decide)).trans h19t,
        (hcs_f2 .x20 (by decide) (by decide) (by decide)).trans h20t,
        by rw [hrf2 .x21, hx21_f1]; congr 1,
        (hcs_f2 .x22 (by decide) (by decide) (by decide)).trans h22t,
        fun r hr h1 h18 h19 h20 h21 h22 h23 => (hcs_f2 r hr h1 h21).trans (hcst r hr h1 h18 h19 h20 h21 h22 h23),
        fun a ha hn => by
          rw [hmem_f2_sr.rdW_eq ha (by intro h; apply hn; rcases h with h | h; exact Or.inl h; exact Or.inr ⟨i, by omega, by omega, Or.inr h⟩)]
          have hsr_st : rdW s_sr a = rdW st a := by
            by_cases hi0 : i = 0
            · unfold rdW MachineState.getMem; rw [hsr_eq0 hi0]
            · exact (hsr_nz hi0).1.rdW_eq ha (by intro h; apply hn; rcases h with h | h; exact Or.inl h; exact Or.inr ⟨i, by omega, by omega, Or.inl h⟩)
          rw [hsr_st, hmt.rdW_eq ha (by intro h; apply hn; rcases h with h | ⟨j, hj1, hj2, hj⟩; exact Or.inl h; exact Or.inr ⟨j, hj1, by omega, hj⟩)],
        hInv_f2⟩
  obtain ⟨sE, rloop, hpE, h18E, _, _, h21E, h22E, hcsE, hmE, hInvE⟩ := hloop (hi - lo) le_rfl
  obtain ⟨b0, rb0, hpb0, hmb0, hrb0⟩ := step_bgeu_taken_ex (regions := regions)
    (fetch_of_slice hslice (k := 14) (hfl 14 (by decide)) hpE) hpE
    (by rw [h21E, h22E, show lo + (hi - lo) = hi by omega]) (s8m_pcAt_br myBase (fromIdx := 14) (toIdx := 38) (by decide) (by decide))
  have hsave_b0 : ∀ i < 7, rdW b0 (sb + OFF_S0_STK + 256 + 8 * i) =
      match i with | 0 => pcAt ret | 1 => s0.getReg .x18 | 2 => s0.getReg .x19
                   | 3 => s0.getReg .x20 | 4 => s0.getReg .x21 | 5 => s0.getReg .x22 | _ => s0.getReg .x23 := fun i hi' => by
    have : rdW b0 (sb + OFF_S0_STK + 256 + 8 * i) = rdW sE (sb + OFF_S0_STK + 256 + 8 * i) := by unfold rdW MachineState.getMem; rw [hmb0]
    rw [this, hmE.rdW_eq (by unfold OFF_S0_STK; omega) (by
      rintro (hc | ⟨j, hj1, hj2, hs | hs⟩)
      · unfold CholMod OFF_S0_STK OFF_R_ROW OFF_MU OFF_DIVTMP at hc; omega
      · unfold SizeRedMod fpSlotAddr bEntryAddr psiEntryAddr OFF_S0_STK OFF_DIVTMP OFF_FP_TB OFF_BTMP OFF_PB0 OFF_MU_ROW OFF_PSI_ARR at hs
        have hmul : j * k + k ≤ 65 * 65 := by
          have h := Nat.mul_le_mul (show j + 1 ≤ 65 by omega) hk65
          rw [Nat.add_mul, Nat.one_mul] at h; exact h
        omega
      · unfold StoreRowMod muTriAddr dEntryAddr OFF_S0_STK OFF_DIVTMP OFF_MU OFF_D at hs
        rcases hs with h | ⟨t, ht, h1, h2⟩ | h
        · omega
        · have : j * (j - 1) ≤ 64 * 63 := Nat.mul_le_mul (by omega) (by omega); omega
        · omega)]
    exact hsave1 i hi'
  obtain ⟨sf, repi, hpcf, hmf, hcsf⟩ := s8Epi6_spec hsl_epi mem (by decide) (by decide) hret hpb0
    ((hrb0 .x18).trans h18E) hsave_b0
    (fun r hr h1 h18 h19 h20 h21 h22 h23 => (hrb0 r).trans (hcsE r hr h1 h18 h19 h20 h21 h22 h23)) hra
  have hmf_E : sf.mem = sE.mem := hmf.trans hmb0
  have rtot := (((GuardedRunsLe.of_exact r1).thenDo rloop).thenDo (GuardedRunsLe.of_exact rb0)).thenDo (GuardedRunsLe.of_exact repi)
  have hcy_fin : 14 + (hi - lo) * SR_RNG_ROW_CYC + 1 + 8 ≤ (hi - lo) * SR_RNG_ROW_CYC + 50 := by
    clear * -; omega
  refine ⟨sf, rtot.mono hcy_fin hcy_fin, hpcf,
    fun a ha hn => by
      have : rdW sf a = rdW sE a := by unfold rdW MachineState.getMem; rw [hmf_E]
      rw [this, hmE.rdW_eq ha (by unfold SizeRedRngMod at hn; rw [show lo + (hi - lo) = hi by omega]; exact fun h => hn (Or.inr h)),
          hm1.rdW_eq ha (by unfold SizeRedRngMod at hn; exact fun h => hn (Or.inl h))],
    hcsf, C.inv_mem hi sE sf hmf_E.symm (by rwa [show lo + (hi - lo) = hi by omega] at hInvE)⟩

-- =====================================================================
-- Section 3: `fpSweepPrimal16Code` (44 instrs) & `fpSweepDual16Code` (39 instrs)
-- =====================================================================

/-- Relocatable forward primal `β = 16` sweep (`44` instrs, save frame `[320..376)`):
for `cur = a .. a + cnt - 1`, runs `fpLLLRange(cur, cur+16)` + `fpPrimalSvpRaw(cur, 16)` + `fpSizeRedRng(cur, cur+1)`.
Args: `x10 = sb`, `x11 = k`, `x12 = a`, `x13 = cnt`, `x1 = pcAt ret`. Preserves ALL `IsCalleeSaved`. -/
def fpSweepPrimal16Code (myBase : Nat) (M : S8MidBases) : List Instruction :=
  s8Pro6 320 ++
  [ .base (.ADD  .x22 .x21 .x22)                                   -- 14: end = a + cnt
  , .base (.ADDI .x23 .x21 (0 : BitVec 12))                        -- 15: a (saved start)
  , .base (.BGEU .x21 .x22 (relBranchOff 16 36))                   -- 16: if cur >= end goto 36
  -- fpLLLRange(sb, k, a, end+16, 0, 0) [17..23]
  , .base (.ADDI .x10 .x19 (0 : BitVec 12))                        -- 17
  , .base (.ADDI .x11 .x20 (0 : BitVec 12))                        -- 18
  , .base (.ADDI .x12 .x23 (0 : BitVec 12))                        -- 19: a
  , .base (.ADDI .x13 .x22 (16 : BitVec 12))                       -- 20: end + 16 = a + n
  , .base (.ADDI .x14 .x0  (0 : BitVec 12))                        -- 21
  , .base (.ADDI .x15 .x0  (0 : BitVec 12))                        -- 22
  , .base (.JAL  .x1  (relJalOff (myBase + 23) M.bLLL))            -- 23
  -- fpPrimalSvpRaw(sb, k, cur, 16) [24..28]
  , .base (.ADDI .x10 .x19 (0 : BitVec 12))                        -- 24
  , .base (.ADDI .x11 .x20 (0 : BitVec 12))                        -- 25
  , .base (.ADDI .x12 .x21 (0 : BitVec 12))                        -- 26
  , .base (.ADDI .x13 .x0  (16 : BitVec 12))                       -- 27: 16
  , .base (.JAL  .x1  (relJalOff (myBase + 28) M.bPrimRaw))        -- 28
  -- fpSizeRedRng(sb, k, cur, cur+1) [29..33]
  , .base (.ADDI .x10 .x19 (0 : BitVec 12))                        -- 29
  , .base (.ADDI .x11 .x20 (0 : BitVec 12))                        -- 30
  , .base (.ADDI .x12 .x21 (0 : BitVec 12))                        -- 31
  , .base (.ADDI .x13 .x21 (1 : BitVec 12))                        -- 32: cur + 1
  , .base (.JAL  .x1  (relJalOff (myBase + 33) M.bSizeRedRng))     -- 33
  , .base (.ADDI .x21 .x21 (1 : BitVec 12))                        -- 34: cur += 1
  , .base (.JAL  .x0  (relJalOff 35 16))                           -- 35: goto 16
  ] ++ s8Epi6 320

theorem fpSweepPrimal16Code_length (myBase : Nat) (M : S8MidBases) :
    (fpSweepPrimal16Code myBase M).length = 44 := rfl

/-- Relocatable backward dual `β = 16` sweep (`39` instrs, save frame `[320..376)`):
for `cur = a + cnt` down to `a + 1`, runs `fpLLLRange(cur, cur+16)` + `fpDualSvpRaw(cur, 16)`.
Args: `x10 = sb`, `x11 = k`, `x12 = a`, `x13 = cnt`, `x1 = pcAt ret`. Preserves ALL `IsCalleeSaved`. -/
def fpSweepDual16Code (myBase : Nat) (M : S8MidBases) : List Instruction :=
  s8Pro6 320 ++
  [ .base (.ADD  .x22 .x21 .x22)                                   -- 14: cur = a + cnt
  , .base (.ADDI .x23 .x22 (16 : BitVec 12))                       -- 15: a + cnt + 16 = a + n
  , .base (.BGEU .x21 .x22 (relBranchOff 16 31))                   -- 16: if a >= cur goto 31
  -- fpLLLRange(sb, k, a, a+n, 0, 0) [17..23]
  , .base (.ADDI .x10 .x19 (0 : BitVec 12))                        -- 17
  , .base (.ADDI .x11 .x20 (0 : BitVec 12))                        -- 18
  , .base (.ADDI .x12 .x21 (0 : BitVec 12))                        -- 19: a
  , .base (.ADDI .x13 .x23 (0 : BitVec 12))                        -- 20: a + n
  , .base (.ADDI .x14 .x0  (0 : BitVec 12))                        -- 21
  , .base (.ADDI .x15 .x0  (0 : BitVec 12))                        -- 22
  , .base (.JAL  .x1  (relJalOff (myBase + 23) M.bLLL))            -- 23
  -- fpDualSvpRaw(sb, k, cur, 16) [24..28]
  , .base (.ADDI .x10 .x19 (0 : BitVec 12))                        -- 24
  , .base (.ADDI .x11 .x20 (0 : BitVec 12))                        -- 25
  , .base (.ADDI .x12 .x22 (0 : BitVec 12))                        -- 26: cur
  , .base (.ADDI .x13 .x0  (16 : BitVec 12))                       -- 27: 16
  , .base (.JAL  .x1  (relJalOff (myBase + 28) M.bDualRaw))        -- 28
  , .base (.ADDI .x22 .x22 (BitVec.ofInt 12 (-1)))                 -- 29: cur -= 1
  , .base (.JAL  .x0  (relJalOff 30 16))                           -- 30: goto 16
  ] ++ s8Epi6 320

theorem fpSweepDual16Code_length (myBase : Nat) (M : S8MidBases) :
    (fpSweepDual16Code myBase M).length = 39 := rfl

-- =====================================================================
-- Section 4: `S8MidBases.SlicesOk` & Compositional Specifications
-- =====================================================================

/-- Unified slices witness for `S8MidBases`. -/
structure S8MidBases.SlicesOk (M : S8MidBases) (image : Image) : Prop where
  hL          : M.L.SlicesOk image
  hS          : M.S.SlicesOk image
  hLLL        : SliceAt image M.bLLL (fpLLLRangeCode M.bLLL M.L)
  hPrimRaw    : SliceAt image M.bPrimRaw (fpPrimalSvpRawCode M.bPrimRaw M.S)
  hDualRaw    : SliceAt image M.bDualRaw (fpDualSvpRawCode M.bDualRaw M.S)
  hSizeRedRng : SliceAt image M.bSizeRedRng (fpSizeRedRngCode M.bSizeRedRng M.L)
  hSweepP16   : SliceAt image M.bSweepP16 (fpSweepPrimal16Code M.bSweepP16 M)
  hSweepD16   : SliceAt image M.bSweepD16 (fpSweepDual16Code M.bSweepD16 M)
  hbLLL       : M.bLLL + 89 < 2 ^ 17
  hbPrimRaw   : M.bPrimRaw + 41 < 2 ^ 17
  hbDualRaw   : M.bDualRaw + 50 < 2 ^ 17
  hbSizeRedR  : M.bSizeRedRng + 46 < 2 ^ 17
  hbSweepP16  : M.bSweepP16 + 44 < 2 ^ 17
  hbSweepD16  : M.bSweepD16 + 39 < 2 ^ 17

/-- Region-A scratch/working region modified by `S8` middle-layer calls (strictly below `OFF_S0_STK + 448`!). -/
def S8WorkMod (sb offStk a : Nat) : Prop :=
  InRange a (sb + OFF_S0_STK) (sb + OFF_S0_STK + offStk) ∨
  (sb + OFF_FP_TB ≤ a ∧ a < sb + OFF_S0_STK) ∨
  InRange a (sb + OFF_BESTX) (sb + OFF_BESTX + 256)

/-- Helper: `LLLRangeMod`, `SvpRawMod`, and `SizeRedRngMod` are ALL contained in `S8WorkMod sb 320`! -/
theorem s8_submods_in_work {sb k lo hi a : Nat} (hk65 : k ≤ 65) (hhi65 : hi ≤ 65) :
    (LLLRangeMod sb k lo hi 0 a → S8WorkMod sb 320 a) ∧
    (lo ≤ hi → hi - lo ≤ 32 → SvpRawMod sb k lo (hi - lo) a → S8WorkMod sb 320 a) ∧
    (SizeRedRngMod sb k lo hi a → S8WorkMod sb 320 a) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro (h | h)
    · left; unfold InRange; omega
    · right; left
      rcases h with hc | hl | ⟨i, _, hi', hs | hst | ⟨_, hsw⟩⟩
      · unfold CholMod OFF_R_ROW OFF_MU OFF_DIVTMP at hc; unfold OFF_FP_TB OFF_S0_STK; omega
      · unfold LovTestMod fpSlotAddr OFF_DIVTMP OFF_FP_TB at hl; unfold OFF_FP_TB OFF_S0_STK; omega
      · unfold SizeRedMod fpSlotAddr bEntryAddr OFF_PB0 OFF_DIVTMP OFF_FP_TB OFF_BTMP OFF_MU_ROW at hs; unfold OFF_FP_TB OFF_S0_STK
        have hmul : i * k + k ≤ 65 * 65 := by
          have h := Nat.mul_le_mul (show i + 1 ≤ 65 by omega) hk65
          rw [Nat.add_mul, Nat.one_mul] at h; exact h
        rcases hs with h1 | h1 | h1 | h1 | h1 | ⟨h0, _⟩ <;> [omega; omega; omega; omega; omega; exact absurd rfl h0]
      · unfold StoreRowMod muTriAddr dEntryAddr OFF_DIVTMP OFF_MU OFF_D at hst; unfold OFF_FP_TB OFF_S0_STK
        rcases hst with h1 | ⟨j, hj, h1, h2⟩ | h1
        · omega
        · have : i * (i - 1) ≤ 64 * 63 := Nat.mul_le_mul (by omega) (by omega); omega
        · omega
      · unfold SwapRowsMod bEntryAddr OFF_PB0 at hsw; unfold OFF_FP_TB OFF_S0_STK
        have hmul : i * k + k ≤ 65 * 65 := by
          have h := Nat.mul_le_mul (show i + 1 ≤ 65 by omega) hk65
          rw [Nat.add_mul, Nat.one_mul] at h; exact h
        have hmul0 : (i - 1) * k + k ≤ 65 * 65 := by
          have h := Nat.mul_le_mul (show (i - 1) + 1 ≤ 65 by omega) hk65
          rw [Nat.add_mul, Nat.one_mul] at h; exact h
        rcases hsw with h1 | h1 | ⟨h0, _⟩ <;> [omega; omega; exact absurd rfl h0]
  · intro hlo_hi hq32 h; unfold SvpRawMod at h
    rcases h with h1 | h1 | h1 | h1 | h1
    · left; unfold InRange at h1 ⊢; omega
    · right; right; unfold InRange at h1 ⊢; omega
    · right; left; unfold InRange OFF_ENUM at h1; unfold OFF_FP_TB OFF_S0_STK; omega
    · right; left; unfold InRange OFF_DUAL at h1; unfold OFF_FP_TB OFF_S0_STK; omega
    · right; left; unfold InRange OFF_PB0 at h1; unfold OFF_FP_TB OFF_S0_STK
      have : (lo + (hi - lo)) * k ≤ 65 * 65 := Nat.mul_le_mul (by omega) hk65
      omega
  · rintro (h | hc | ⟨i, _, hi', hs | hst⟩)
    · left; unfold InRange at h ⊢; omega
    · right; left; unfold CholMod OFF_R_ROW OFF_MU OFF_DIVTMP at hc; unfold OFF_FP_TB OFF_S0_STK; omega
    · right; left; unfold SizeRedMod fpSlotAddr bEntryAddr OFF_PB0 OFF_DIVTMP OFF_FP_TB OFF_BTMP OFF_MU_ROW at hs; unfold OFF_FP_TB OFF_S0_STK
      have hmul : i * k + k ≤ 65 * 65 := by
        have h := Nat.mul_le_mul (show i + 1 ≤ 65 by omega) hk65
        rw [Nat.add_mul, Nat.one_mul] at h; exact h
      rcases hs with h1 | h1 | h1 | h1 | h1 | ⟨h0, _⟩ <;> [omega; omega; omega; omega; omega; exact absurd rfl h0]
    · right; left; unfold StoreRowMod muTriAddr dEntryAddr OFF_DIVTMP OFF_MU OFF_D at hst; unfold OFF_FP_TB OFF_S0_STK
      rcases hst with h1 | ⟨j, hj, h1, h2⟩ | h1
      · omega
      · have : i * (i - 1) ≤ 64 * 63 := Nat.mul_le_mul (by omega) (by omega); omega
      · omega

/-- Compositional helper: a single verified call (`JAL x1 target`) with arbitrary `P -> Q` transition
and memory invariance of `Q`. -/
structure CallStep (regions : MemoryRegions) (image : Image) (sb target offStk cy : Nat)
    (P Q : State → Prop) (argSetup : State → Prop) : Prop where
  q_mem : ∀ s1 s2, s1.mem = s2.mem → Q s1 → Q s2
  run : ∀ s ret, 0x1000 + 4 * ret < 2 ^ 64 → s.pc = pcAt target → s.getReg .x1 = pcAt ret →
    argSetup s → P s →
    ∃ s' : State, GuardedRunsLe regions image s s' cy cy ∧
      s'.pc = pcAt ret ∧
      MemExcept s s' (S8WorkMod sb offStk) ∧
      (∀ r, IsCalleeSaved r → s'.getReg r = s.getReg r) ∧
      Q s'

/-- Helper: execute `[ADDI x10 x19 0, ADDI x11 x20 0, ADDI x12 r2 0, ADDI x13 r3 imm, JAL x1 target]` + `CallStep`. -/
theorem s8_exec_call4_addi {regions : MemoryRegions} {image : Image}
    {base target sb offStk cy : Nat} {r2 r3 : Reg} {imm : BitVec 12} {P Q : State → Prop} {s0 : State}
    (hsl : SliceAt image base
      [ .base (.ADDI .x10 .x19 (0 : BitVec 12)), .base (.ADDI .x11 .x20 (0 : BitVec 12))
      , .base (.ADDI .x12 r2 (0 : BitVec 12)), .base (.ADDI .x13 r3 imm)
      , .base (.JAL .x1 (relJalOff (base + 4) target)) ])
    (hba : base + 5 < 2 ^ 17) (htgt : target < 2 ^ 17)
    (hr2 : r2 ≠ .x10 ∧ r2 ≠ .x11) (hr3 : r3 ≠ .x10 ∧ r3 ≠ .x11 ∧ r3 ≠ .x12)
    (hP_mem : ∀ s1 s2, s1.mem = s2.mem → P s1 → P s2)
    (hcall : CallStep regions image sb target offStk cy P Q
      (fun s => s.getReg .x10 = s0.getReg .x19 ∧ s.getReg .x11 = s0.getReg .x20 ∧
        s.getReg .x12 = s0.getReg r2 ∧ s.getReg .x13 = s0.getReg r3 + signExtend12 imm))
    (hpc : s0.pc = pcAt base) (hP : P s0) :
    ∃ sf : State, GuardedRunsLe regions image s0 sf (cy + 5) (cy + 5) ∧
      sf.pc = pcAt (base + 5) ∧
      MemExcept s0 sf (S8WorkMod sb offStk) ∧
      (∀ r, IsCalleeSaved r → r ≠ .x1 → sf.getReg r = s0.getReg r) ∧
      Q sf := by
  have hfl : ∀ t < 5, t < ([ .base (.ADDI .x10 .x19 (0 : BitVec 12)), .base (.ADDI .x11 .x20 (0 : BitVec 12))
      , .base (.ADDI .x12 r2 (0 : BitVec 12)), .base (.ADDI .x13 r3 imm)
      , .base (.JAL .x1 (relJalOff (base + 4) target)) ] : List Instruction).length := fun _ h => h
  obtain ⟨s1, r1, hp1, hm1, hx10, hr1⟩ := step_mv_ex (regions := regions) (fetch_of_slice hsl (k := 0) (hfl 0 (by decide)) hpc) hpc (by decide)
  obtain ⟨s2, r2', hp2, hm2, hx11, hr2'⟩ := step_mv_ex (regions := regions) (fetch_of_slice hsl (k := 1) (hfl 1 (by decide)) hp1) hp1 (by decide)
  obtain ⟨s3, r3', hp3, hm3, hx12, hr3'⟩ := step_mv_ex (regions := regions) (fetch_of_slice hsl (k := 2) (hfl 2 (by decide)) hp2) hp2 (by decide)
  obtain ⟨s4, r4, hp4, hm4, hx13, hr4⟩ := step_addi_ex (regions := regions) (fetch_of_slice hsl (k := 3) (hfl 3 (by decide)) hp3) hp3 (by decide)
  obtain ⟨s5, r5, hp5, hm5, hx1, hr5⟩ := step_jal_ex (regions := regions) (fetch_of_slice hsl (k := 4) (hfl 4 (by decide)) hp4) hp4
    (pcAt_jl_small (by omega) (by omega)) (by decide)
  have hm5_0 : s5.mem = s0.mem := hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1)))
  have hcs5 : ∀ r, IsCalleeSaved r → r ≠ .x1 → s5.getReg r = s0.getReg r := fun r hr h1 =>
    (hr5 r h1).trans ((hr4 r (s8m_cs_ne hr).2.2.2.2.1).trans ((hr3' r (s8m_cs_ne hr).2.2.2.1).trans
      ((hr2' r (s8m_cs_ne hr).2.2.1).trans (hr1 r (s8m_cs_ne hr).2.1))))
  obtain ⟨sf, rf, hpf, hmf, hcsf, hQf⟩ := hcall.run s5 (base + 5) (ret_lt_pow64_of_small (by omega)) hp5 hx1
    ⟨by rw [hr5 .x10 (by decide), hr4 .x10 (by decide), hr3' .x10 (by decide), hr2' .x10 (by decide), hx10],
     by rw [hr5 .x11 (by decide), hr4 .x11 (by decide), hr3' .x11 (by decide), hx11, hr1 .x20 (by decide)],
     by rw [hr5 .x12 (by decide), hr4 .x12 (by decide), hx12, hr2' r2 hr2.2, hr1 r2 hr2.1],
     by rw [hr5 .x13 (by decide), hx13, hr3' r3 hr3.2.2, hr2' r3 hr3.2.1, hr1 r3 hr3.1]⟩
    (hP_mem s0 s5 hm5_0.symm hP)
  have rpre := (((r1.thenDo r2').thenDo r3').thenDo r4).thenDo r5
  refine ⟨sf, ((GuardedRunsLe.of_exact rpre).thenDo rf).mono (by omega) (by omega), hpf,
    fun a ha hn => by rw [hmf.rdW_eq ha hn]; unfold rdW MachineState.getMem; rw [hm5_0],
    fun r hr h1 => (hcsf r hr).trans (hcs5 r hr h1), hQf⟩

/-- Helper: execute `[ADDI x10 x19 0, ADDI x11 x20 0, ADD x12 x21 x23, ADDI x13 x0 imm, JAL x1 target]` + `CallStep`. -/
theorem s8_exec_call4_add_li {regions : MemoryRegions} {image : Image}
    {base target sb offStk cy : Nat} {imm : BitVec 12} {P Q : State → Prop} {s0 : State}
    (hsl : SliceAt image base
      [ .base (.ADDI .x10 .x19 (0 : BitVec 12)), .base (.ADDI .x11 .x20 (0 : BitVec 12))
      , .base (.ADD .x12 .x21 .x23), .base (.ADDI .x13 .x0 imm)
      , .base (.JAL .x1 (relJalOff (base + 4) target)) ])
    (hba : base + 5 < 2 ^ 17) (htgt : target < 2 ^ 17)
    (hP_mem : ∀ s1 s2, s1.mem = s2.mem → P s1 → P s2)
    (hcall : CallStep regions image sb target offStk cy P Q
      (fun s => s.getReg .x10 = s0.getReg .x19 ∧ s.getReg .x11 = s0.getReg .x20 ∧
        s.getReg .x12 = s0.getReg .x21 + s0.getReg .x23 ∧ s.getReg .x13 = signExtend12 imm))
    (hpc : s0.pc = pcAt base) (hP : P s0) :
    ∃ sf : State, GuardedRunsLe regions image s0 sf (cy + 5) (cy + 5) ∧
      sf.pc = pcAt (base + 5) ∧
      MemExcept s0 sf (S8WorkMod sb offStk) ∧
      (∀ r, IsCalleeSaved r → r ≠ .x1 → sf.getReg r = s0.getReg r) ∧
      Q sf := by
  have hfl : ∀ t < 5, t < ([ .base (.ADDI .x10 .x19 (0 : BitVec 12)), .base (.ADDI .x11 .x20 (0 : BitVec 12))
      , .base (.ADD .x12 .x21 .x23), .base (.ADDI .x13 .x0 imm)
      , .base (.JAL .x1 (relJalOff (base + 4) target)) ] : List Instruction).length := fun _ h => h
  obtain ⟨s1, r1, hp1, hm1, hx10, hr1⟩ := step_mv_ex (regions := regions) (fetch_of_slice hsl (k := 0) (hfl 0 (by decide)) hpc) hpc (by decide)
  obtain ⟨s2, r2', hp2, hm2, hx11, hr2'⟩ := step_mv_ex (regions := regions) (fetch_of_slice hsl (k := 1) (hfl 1 (by decide)) hp1) hp1 (by decide)
  obtain ⟨s3, r3', hp3, hm3, hx12, hr3'⟩ := step_add_ex (regions := regions) (fetch_of_slice hsl (k := 2) (hfl 2 (by decide)) hp2) hp2 (by decide)
  obtain ⟨s4, r4, hp4, hm4, hx13, hr4⟩ := step_li12_ex (regions := regions) (fetch_of_slice hsl (k := 3) (hfl 3 (by decide)) hp3) hp3 (by decide)
  obtain ⟨s5, r5, hp5, hm5, hx1, hr5⟩ := step_jal_ex (regions := regions) (fetch_of_slice hsl (k := 4) (hfl 4 (by decide)) hp4) hp4
    (pcAt_jl_small (by omega) (by omega)) (by decide)
  have hm5_0 : s5.mem = s0.mem := hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1)))
  have hcs5 : ∀ r, IsCalleeSaved r → r ≠ .x1 → s5.getReg r = s0.getReg r := fun r hr h1 =>
    (hr5 r h1).trans ((hr4 r (s8m_cs_ne hr).2.2.2.2.1).trans ((hr3' r (s8m_cs_ne hr).2.2.2.1).trans
      ((hr2' r (s8m_cs_ne hr).2.2.1).trans (hr1 r (s8m_cs_ne hr).2.1))))
  obtain ⟨sf, rf, hpf, hmf, hcsf, hQf⟩ := hcall.run s5 (base + 5) (ret_lt_pow64_of_small (by omega)) hp5 hx1
    ⟨by rw [hr5 .x10 (by decide), hr4 .x10 (by decide), hr3' .x10 (by decide), hr2' .x10 (by decide), hx10],
     by rw [hr5 .x11 (by decide), hr4 .x11 (by decide), hr3' .x11 (by decide), hx11, hr1 .x20 (by decide)],
     by rw [hr5 .x12 (by decide), hr4 .x12 (by decide), hx12, hr2' .x21 (by decide), hr1 .x21 (by decide), hr2' .x23 (by decide), hr1 .x23 (by decide)],
     by rw [hr5 .x13 (by decide), hx13]⟩
    (hP_mem s0 s5 hm5_0.symm hP)
  have rpre := (((r1.thenDo r2').thenDo r3').thenDo r4).thenDo r5
  refine ⟨sf, ((GuardedRunsLe.of_exact rpre).thenDo rf).mono (by omega) (by omega), hpf,
    fun a ha hn => by rw [hmf.rdW_eq ha hn]; unfold rdW MachineState.getMem; rw [hm5_0],
    fun r hr h1 => (hcsf r hr).trans (hcs5 r hr h1), hQf⟩

/-- Helper: execute 7-instr `fpLLLRange(sb, k, lo_r, lo_r + imm, 0, 0)` call. -/
theorem s8_exec_lll_addi {regions : MemoryRegions} {image : Image}
    {base bLLL sb offStk cy : Nat} {rLo : Reg} {imm : BitVec 12} {P Q : State → Prop} {s0 : State}
    (hsl : SliceAt image base
      [ .base (.ADDI .x10 .x19 (0 : BitVec 12)), .base (.ADDI .x11 .x20 (0 : BitVec 12))
      , .base (.ADDI .x12 rLo (0 : BitVec 12)), .base (.ADDI .x13 rLo imm)
      , .base (.ADDI .x14 .x0 (0 : BitVec 12)), .base (.ADDI .x15 .x0 (0 : BitVec 12))
      , .base (.JAL .x1 (relJalOff (base + 6) bLLL)) ])
    (hba : base + 7 < 2 ^ 17) (hbLLL : bLLL < 2 ^ 17)
    (hrLo : rLo ≠ .x10 ∧ rLo ≠ .x11 ∧ rLo ≠ .x12)
    (hP_mem : ∀ s1 s2, s1.mem = s2.mem → P s1 → P s2)
    (hcall : CallStep regions image sb bLLL offStk cy P Q
      (fun s => s.getReg .x10 = s0.getReg .x19 ∧ s.getReg .x11 = s0.getReg .x20 ∧
        s.getReg .x12 = s0.getReg rLo ∧ s.getReg .x13 = s0.getReg rLo + signExtend12 imm ∧
        s.getReg .x14 = 0#64 ∧ s.getReg .x15 = 0#64))
    (hpc : s0.pc = pcAt base) (hP : P s0) :
    ∃ sf : State, GuardedRunsLe regions image s0 sf (cy + 7) (cy + 7) ∧
      sf.pc = pcAt (base + 7) ∧
      MemExcept s0 sf (S8WorkMod sb offStk) ∧
      (∀ r, IsCalleeSaved r → r ≠ .x1 → sf.getReg r = s0.getReg r) ∧
      Q sf := by
  have hfl : ∀ t < 7, t < ([ .base (.ADDI .x10 .x19 (0 : BitVec 12)), .base (.ADDI .x11 .x20 (0 : BitVec 12))
      , .base (.ADDI .x12 rLo (0 : BitVec 12)), .base (.ADDI .x13 rLo imm)
      , .base (.ADDI .x14 .x0 (0 : BitVec 12)), .base (.ADDI .x15 .x0 (0 : BitVec 12))
      , .base (.JAL .x1 (relJalOff (base + 6) bLLL)) ] : List Instruction).length := fun _ h => h
  obtain ⟨s1, r1, hp1, hm1, hx10, hr1⟩ := step_mv_ex (regions := regions) (fetch_of_slice hsl (k := 0) (hfl 0 (by decide)) hpc) hpc (by decide)
  obtain ⟨s2, r2', hp2, hm2, hx11, hr2'⟩ := step_mv_ex (regions := regions) (fetch_of_slice hsl (k := 1) (hfl 1 (by decide)) hp1) hp1 (by decide)
  obtain ⟨s3, r3', hp3, hm3, hx12, hr3'⟩ := step_mv_ex (regions := regions) (fetch_of_slice hsl (k := 2) (hfl 2 (by decide)) hp2) hp2 (by decide)
  obtain ⟨s4, r4, hp4, hm4, hx13, hr4⟩ := step_addi_ex (regions := regions) (fetch_of_slice hsl (k := 3) (hfl 3 (by decide)) hp3) hp3 (by decide)
  obtain ⟨s5, r5, hp5, hm5, hx14, hr5⟩ := step_li12_ex (regions := regions) (fetch_of_slice hsl (k := 4) (hfl 4 (by decide)) hp4) hp4 (by decide)
  obtain ⟨s6, r6, hp6, hm6, hx15, hr6⟩ := step_li12_ex (regions := regions) (fetch_of_slice hsl (k := 5) (hfl 5 (by decide)) hp5) hp5 (by decide)
  obtain ⟨s7, r7, hp7, hm7, hx1, hr7⟩ := step_jal_ex (regions := regions) (fetch_of_slice hsl (k := 6) (hfl 6 (by decide)) hp6) hp6
    (pcAt_jl_small (by omega) (by omega)) (by decide)
  have hm7_0 : s7.mem = s0.mem := hm7.trans (hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1)))))
  have hcs7 : ∀ r, IsCalleeSaved r → r ≠ .x1 → s7.getReg r = s0.getReg r := fun r hr h1 =>
    (hr7 r h1).trans ((hr6 r (s8m_cs_ne hr).2.2.2.2.2.2).trans ((hr5 r (s8m_cs_ne hr).2.2.2.2.2.1).trans
      ((hr4 r (s8m_cs_ne hr).2.2.2.2.1).trans ((hr3' r (s8m_cs_ne hr).2.2.2.1).trans
        ((hr2' r (s8m_cs_ne hr).2.2.1).trans (hr1 r (s8m_cs_ne hr).2.1))))))
  obtain ⟨sf, rf, hpf, hmf, hcsf, hQf⟩ := hcall.run s7 (base + 7) (ret_lt_pow64_of_small (by omega)) hp7 hx1
    ⟨by rw [hr7 .x10 (by decide), hr6 .x10 (by decide), hr5 .x10 (by decide), hr4 .x10 (by decide), hr3' .x10 (by decide), hr2' .x10 (by decide), hx10],
     by rw [hr7 .x11 (by decide), hr6 .x11 (by decide), hr5 .x11 (by decide), hr4 .x11 (by decide), hr3' .x11 (by decide), hx11, hr1 .x20 (by decide)],
     by rw [hr7 .x12 (by decide), hr6 .x12 (by decide), hr5 .x12 (by decide), hr4 .x12 (by decide), hx12, hr2' rLo hrLo.2.1, hr1 rLo hrLo.1],
     by rw [hr7 .x13 (by decide), hr6 .x13 (by decide), hr5 .x13 (by decide), hx13, hr3' rLo hrLo.2.2, hr2' rLo hrLo.2.1, hr1 rLo hrLo.1],
     by rw [hr7 .x14 (by decide), hr6 .x14 (by decide), hx14]; decide,
     by rw [hr7 .x15 (by decide), hx15]; decide⟩
    (hP_mem s0 s7 hm7_0.symm hP)
  have rpre := (((((r1.thenDo r2').thenDo r3').thenDo r4).thenDo r5).thenDo r6).thenDo r7
  refine ⟨sf, ((GuardedRunsLe.of_exact rpre).thenDo rf).mono (by omega) (by omega), hpf,
    fun a ha hn => by rw [hmf.rdW_eq ha hn]; unfold rdW MachineState.getMem; rw [hm7_0],
    fun r hr h1 => (hcsf r hr).trans (hcs7 r hr h1), hQf⟩

/-- Helper: execute 7-instr `fpLLLRange(sb, k, x21, x21 + x22, 0, 0)` call. -/
theorem s8_exec_lll_add {regions : MemoryRegions} {image : Image}
    {base bLLL sb offStk cy : Nat} {P Q : State → Prop} {s0 : State}
    (hsl : SliceAt image base
      [ .base (.ADDI .x10 .x19 (0 : BitVec 12)), .base (.ADDI .x11 .x20 (0 : BitVec 12))
      , .base (.ADDI .x12 .x21 (0 : BitVec 12)), .base (.ADD .x13 .x21 .x22)
      , .base (.ADDI .x14 .x0 (0 : BitVec 12)), .base (.ADDI .x15 .x0 (0 : BitVec 12))
      , .base (.JAL .x1 (relJalOff (base + 6) bLLL)) ])
    (hba : base + 7 < 2 ^ 17) (hbLLL : bLLL < 2 ^ 17)
    (hP_mem : ∀ s1 s2, s1.mem = s2.mem → P s1 → P s2)
    (hcall : CallStep regions image sb bLLL offStk cy P Q
      (fun s => s.getReg .x10 = s0.getReg .x19 ∧ s.getReg .x11 = s0.getReg .x20 ∧
        s.getReg .x12 = s0.getReg .x21 ∧ s.getReg .x13 = s0.getReg .x21 + s0.getReg .x22 ∧
        s.getReg .x14 = 0#64 ∧ s.getReg .x15 = 0#64))
    (hpc : s0.pc = pcAt base) (hP : P s0) :
    ∃ sf : State, GuardedRunsLe regions image s0 sf (cy + 7) (cy + 7) ∧
      sf.pc = pcAt (base + 7) ∧
      MemExcept s0 sf (S8WorkMod sb offStk) ∧
      (∀ r, IsCalleeSaved r → r ≠ .x1 → sf.getReg r = s0.getReg r) ∧
      Q sf := by
  have hfl : ∀ t < 7, t < ([ .base (.ADDI .x10 .x19 (0 : BitVec 12)), .base (.ADDI .x11 .x20 (0 : BitVec 12))
      , .base (.ADDI .x12 .x21 (0 : BitVec 12)), .base (.ADD .x13 .x21 .x22)
      , .base (.ADDI .x14 .x0 (0 : BitVec 12)), .base (.ADDI .x15 .x0 (0 : BitVec 12))
      , .base (.JAL .x1 (relJalOff (base + 6) bLLL)) ] : List Instruction).length := fun _ h => h
  obtain ⟨s1, r1, hp1, hm1, hx10, hr1⟩ := step_mv_ex (regions := regions) (fetch_of_slice hsl (k := 0) (hfl 0 (by decide)) hpc) hpc (by decide)
  obtain ⟨s2, r2', hp2, hm2, hx11, hr2'⟩ := step_mv_ex (regions := regions) (fetch_of_slice hsl (k := 1) (hfl 1 (by decide)) hp1) hp1 (by decide)
  obtain ⟨s3, r3', hp3, hm3, hx12, hr3'⟩ := step_mv_ex (regions := regions) (fetch_of_slice hsl (k := 2) (hfl 2 (by decide)) hp2) hp2 (by decide)
  obtain ⟨s4, r4, hp4, hm4, hx13, hr4⟩ := step_add_ex (regions := regions) (fetch_of_slice hsl (k := 3) (hfl 3 (by decide)) hp3) hp3 (by decide)
  obtain ⟨s5, r5, hp5, hm5, hx14, hr5⟩ := step_li12_ex (regions := regions) (fetch_of_slice hsl (k := 4) (hfl 4 (by decide)) hp4) hp4 (by decide)
  obtain ⟨s6, r6, hp6, hm6, hx15, hr6⟩ := step_li12_ex (regions := regions) (fetch_of_slice hsl (k := 5) (hfl 5 (by decide)) hp5) hp5 (by decide)
  obtain ⟨s7, r7, hp7, hm7, hx1, hr7⟩ := step_jal_ex (regions := regions) (fetch_of_slice hsl (k := 6) (hfl 6 (by decide)) hp6) hp6
    (pcAt_jl_small (by omega) (by omega)) (by decide)
  have hm7_0 : s7.mem = s0.mem := hm7.trans (hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1)))))
  have hcs7 : ∀ r, IsCalleeSaved r → r ≠ .x1 → s7.getReg r = s0.getReg r := fun r hr h1 =>
    (hr7 r h1).trans ((hr6 r (s8m_cs_ne hr).2.2.2.2.2.2).trans ((hr5 r (s8m_cs_ne hr).2.2.2.2.2.1).trans
      ((hr4 r (s8m_cs_ne hr).2.2.2.2.1).trans ((hr3' r (s8m_cs_ne hr).2.2.2.1).trans
        ((hr2' r (s8m_cs_ne hr).2.2.1).trans (hr1 r (s8m_cs_ne hr).2.1))))))
  obtain ⟨sf, rf, hpf, hmf, hcsf, hQf⟩ := hcall.run s7 (base + 7) (ret_lt_pow64_of_small (by omega)) hp7 hx1
    ⟨by rw [hr7 .x10 (by decide), hr6 .x10 (by decide), hr5 .x10 (by decide), hr4 .x10 (by decide), hr3' .x10 (by decide), hr2' .x10 (by decide), hx10],
     by rw [hr7 .x11 (by decide), hr6 .x11 (by decide), hr5 .x11 (by decide), hr4 .x11 (by decide), hr3' .x11 (by decide), hx11, hr1 .x20 (by decide)],
     by rw [hr7 .x12 (by decide), hr6 .x12 (by decide), hr5 .x12 (by decide), hr4 .x12 (by decide), hx12, hr2' .x21 (by decide), hr1 .x21 (by decide)],
     by rw [hr7 .x13 (by decide), hr6 .x13 (by decide), hr5 .x13 (by decide), hx13, hr3' .x21 (by decide), hr2' .x21 (by decide), hr1 .x21 (by decide), hr3' .x22 (by decide), hr2' .x22 (by decide), hr1 .x22 (by decide)],
     by rw [hr7 .x14 (by decide), hr6 .x14 (by decide), hx14]; decide,
     by rw [hr7 .x15 (by decide), hx15]; decide⟩
    (hP_mem s0 s7 hm7_0.symm hP)
  have rpre := (((((r1.thenDo r2').thenDo r3').thenDo r4).thenDo r5).thenDo r6).thenDo r7
  refine ⟨sf, ((GuardedRunsLe.of_exact rpre).thenDo rf).mono (by omega) (by omega), hpf,
    fun a ha hn => by rw [hmf.rdW_eq ha hn]; unfold rdW MachineState.getMem; rw [hm7_0],
    fun r hr h1 => (hcsf r hr).trans (hcs7 r hr h1), hQf⟩

/-- Helper: execute 7-instr `fpLLLRange(sb, k, x21 + x23, x21 + x22, 0, 0)` call. -/
theorem s8_exec_lll_add2 {regions : MemoryRegions} {image : Image}
    {base bLLL sb offStk cy : Nat} {P Q : State → Prop} {s0 : State}
    (hsl : SliceAt image base
      [ .base (.ADDI .x10 .x19 (0 : BitVec 12)), .base (.ADDI .x11 .x20 (0 : BitVec 12))
      , .base (.ADD .x12 .x21 .x23), .base (.ADD .x13 .x21 .x22)
      , .base (.ADDI .x14 .x0 (0 : BitVec 12)), .base (.ADDI .x15 .x0 (0 : BitVec 12))
      , .base (.JAL .x1 (relJalOff (base + 6) bLLL)) ])
    (hba : base + 7 < 2 ^ 17) (hbLLL : bLLL < 2 ^ 17)
    (hP_mem : ∀ s1 s2, s1.mem = s2.mem → P s1 → P s2)
    (hcall : CallStep regions image sb bLLL offStk cy P Q
      (fun s => s.getReg .x10 = s0.getReg .x19 ∧ s.getReg .x11 = s0.getReg .x20 ∧
        s.getReg .x12 = s0.getReg .x21 + s0.getReg .x23 ∧ s.getReg .x13 = s0.getReg .x21 + s0.getReg .x22 ∧
        s.getReg .x14 = 0#64 ∧ s.getReg .x15 = 0#64))
    (hpc : s0.pc = pcAt base) (hP : P s0) :
    ∃ sf : State, GuardedRunsLe regions image s0 sf (cy + 7) (cy + 7) ∧
      sf.pc = pcAt (base + 7) ∧
      MemExcept s0 sf (S8WorkMod sb offStk) ∧
      (∀ r, IsCalleeSaved r → r ≠ .x1 → sf.getReg r = s0.getReg r) ∧
      Q sf := by
  have hfl : ∀ t < 7, t < ([ .base (.ADDI .x10 .x19 (0 : BitVec 12)), .base (.ADDI .x11 .x20 (0 : BitVec 12))
      , .base (.ADD .x12 .x21 .x23), .base (.ADD .x13 .x21 .x22)
      , .base (.ADDI .x14 .x0 (0 : BitVec 12)), .base (.ADDI .x15 .x0 (0 : BitVec 12))
      , .base (.JAL .x1 (relJalOff (base + 6) bLLL)) ] : List Instruction).length := fun _ h => h
  obtain ⟨s1, r1, hp1, hm1, hx10, hr1⟩ := step_mv_ex (regions := regions) (fetch_of_slice hsl (k := 0) (hfl 0 (by decide)) hpc) hpc (by decide)
  obtain ⟨s2, r2', hp2, hm2, hx11, hr2'⟩ := step_mv_ex (regions := regions) (fetch_of_slice hsl (k := 1) (hfl 1 (by decide)) hp1) hp1 (by decide)
  obtain ⟨s3, r3', hp3, hm3, hx12, hr3'⟩ := step_add_ex (regions := regions) (fetch_of_slice hsl (k := 2) (hfl 2 (by decide)) hp2) hp2 (by decide)
  obtain ⟨s4, r4, hp4, hm4, hx13, hr4⟩ := step_add_ex (regions := regions) (fetch_of_slice hsl (k := 3) (hfl 3 (by decide)) hp3) hp3 (by decide)
  obtain ⟨s5, r5, hp5, hm5, hx14, hr5⟩ := step_li12_ex (regions := regions) (fetch_of_slice hsl (k := 4) (hfl 4 (by decide)) hp4) hp4 (by decide)
  obtain ⟨s6, r6, hp6, hm6, hx15, hr6⟩ := step_li12_ex (regions := regions) (fetch_of_slice hsl (k := 5) (hfl 5 (by decide)) hp5) hp5 (by decide)
  obtain ⟨s7, r7, hp7, hm7, hx1, hr7⟩ := step_jal_ex (regions := regions) (fetch_of_slice hsl (k := 6) (hfl 6 (by decide)) hp6) hp6
    (pcAt_jl_small (by omega) (by omega)) (by decide)
  have hm7_0 : s7.mem = s0.mem := hm7.trans (hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1)))))
  have hcs7 : ∀ r, IsCalleeSaved r → r ≠ .x1 → s7.getReg r = s0.getReg r := fun r hr h1 =>
    (hr7 r h1).trans ((hr6 r (s8m_cs_ne hr).2.2.2.2.2.2).trans ((hr5 r (s8m_cs_ne hr).2.2.2.2.2.1).trans
      ((hr4 r (s8m_cs_ne hr).2.2.2.2.1).trans ((hr3' r (s8m_cs_ne hr).2.2.2.1).trans
        ((hr2' r (s8m_cs_ne hr).2.2.1).trans (hr1 r (s8m_cs_ne hr).2.1))))))
  obtain ⟨sf, rf, hpf, hmf, hcsf, hQf⟩ := hcall.run s7 (base + 7) (ret_lt_pow64_of_small (by omega)) hp7 hx1
    ⟨by rw [hr7 .x10 (by decide), hr6 .x10 (by decide), hr5 .x10 (by decide), hr4 .x10 (by decide), hr3' .x10 (by decide), hr2' .x10 (by decide), hx10],
     by rw [hr7 .x11 (by decide), hr6 .x11 (by decide), hr5 .x11 (by decide), hr4 .x11 (by decide), hr3' .x11 (by decide), hx11, hr1 .x20 (by decide)],
     by rw [hr7 .x12 (by decide), hr6 .x12 (by decide), hr5 .x12 (by decide), hr4 .x12 (by decide), hx12, hr2' .x21 (by decide), hr1 .x21 (by decide), hr2' .x23 (by decide), hr1 .x23 (by decide)],
     by rw [hr7 .x13 (by decide), hr6 .x13 (by decide), hr5 .x13 (by decide), hx13, hr3' .x21 (by decide), hr2' .x21 (by decide), hr1 .x21 (by decide), hr3' .x22 (by decide), hr2' .x22 (by decide), hr1 .x22 (by decide)],
     by rw [hr7 .x14 (by decide), hr6 .x14 (by decide), hx14]; decide,
     by rw [hr7 .x15 (by decide), hx15]; decide⟩
    (hP_mem s0 s7 hm7_0.symm hP)
  have rpre := (((((r1.thenDo r2').thenDo r3').thenDo r4).thenDo r5).thenDo r6).thenDo r7
  refine ⟨sf, ((GuardedRunsLe.of_exact rpre).thenDo rf).mono (by omega) (by omega), hpf,
    fun a ha hn => by rw [hmf.rdW_eq ha hn]; unfold rdW MachineState.getMem; rw [hm7_0],
    fun r hr h1 => (hcsf r hr).trans (hcs7 r hr h1), hQf⟩

theorem s8_exec_lll_addi2 {regions : MemoryRegions} {image : Image}
    {base bLLL sb offStk cy : Nat} {rLo rHi : Reg} {imm : BitVec 12} {P Q : State → Prop} {s0 : State}
    (hsl : SliceAt image base
      [ .base (.ADDI .x10 .x19 (0 : BitVec 12)), .base (.ADDI .x11 .x20 (0 : BitVec 12))
      , .base (.ADDI .x12 rLo (0 : BitVec 12)), .base (.ADDI .x13 rHi imm)
      , .base (.ADDI .x14 .x0 (0 : BitVec 12)), .base (.ADDI .x15 .x0 (0 : BitVec 12))
      , .base (.JAL .x1 (relJalOff (base + 6) bLLL)) ])
    (hba : base + 7 < 2 ^ 17) (hbLLL : bLLL < 2 ^ 17)
    (hrLo : rLo ≠ .x10 ∧ rLo ≠ .x11) (hrHi : rHi ≠ .x10 ∧ rHi ≠ .x11 ∧ rHi ≠ .x12)
    (hP_mem : ∀ s1 s2, s1.mem = s2.mem → P s1 → P s2)
    (hcall : CallStep regions image sb bLLL offStk cy P Q
      (fun s => s.getReg .x10 = s0.getReg .x19 ∧ s.getReg .x11 = s0.getReg .x20 ∧
        s.getReg .x12 = s0.getReg rLo ∧ s.getReg .x13 = s0.getReg rHi + signExtend12 imm ∧
        s.getReg .x14 = 0#64 ∧ s.getReg .x15 = 0#64))
    (hpc : s0.pc = pcAt base) (hP : P s0) :
    ∃ sf : State, GuardedRunsLe regions image s0 sf (cy + 7) (cy + 7) ∧
      sf.pc = pcAt (base + 7) ∧
      MemExcept s0 sf (S8WorkMod sb offStk) ∧
      (∀ r, IsCalleeSaved r → r ≠ .x1 → sf.getReg r = s0.getReg r) ∧
      Q sf := by
  have hfl : ∀ t < 7, t < ([ .base (.ADDI .x10 .x19 (0 : BitVec 12)), .base (.ADDI .x11 .x20 (0 : BitVec 12))
      , .base (.ADDI .x12 rLo (0 : BitVec 12)), .base (.ADDI .x13 rHi imm)
      , .base (.ADDI .x14 .x0 (0 : BitVec 12)), .base (.ADDI .x15 .x0 (0 : BitVec 12))
      , .base (.JAL .x1 (relJalOff (base + 6) bLLL)) ] : List Instruction).length := fun _ h => h
  obtain ⟨s1, r1, hp1, hm1, hx10, hr1⟩ := step_mv_ex (regions := regions) (fetch_of_slice hsl (k := 0) (hfl 0 (by decide)) hpc) hpc (by decide)
  obtain ⟨s2, r2', hp2, hm2, hx11, hr2'⟩ := step_mv_ex (regions := regions) (fetch_of_slice hsl (k := 1) (hfl 1 (by decide)) hp1) hp1 (by decide)
  obtain ⟨s3, r3', hp3, hm3, hx12, hr3'⟩ := step_mv_ex (regions := regions) (fetch_of_slice hsl (k := 2) (hfl 2 (by decide)) hp2) hp2 (by decide)
  obtain ⟨s4, r4, hp4, hm4, hx13, hr4⟩ := step_addi_ex (regions := regions) (fetch_of_slice hsl (k := 3) (hfl 3 (by decide)) hp3) hp3 (by decide)
  obtain ⟨s5, r5, hp5, hm5, hx14, hr5⟩ := step_li12_ex (regions := regions) (fetch_of_slice hsl (k := 4) (hfl 4 (by decide)) hp4) hp4 (by decide)
  obtain ⟨s6, r6, hp6, hm6, hx15, hr6⟩ := step_li12_ex (regions := regions) (fetch_of_slice hsl (k := 5) (hfl 5 (by decide)) hp5) hp5 (by decide)
  obtain ⟨s7, r7, hp7, hm7, hx1, hr7⟩ := step_jal_ex (regions := regions) (fetch_of_slice hsl (k := 6) (hfl 6 (by decide)) hp6) hp6
    (pcAt_jl_small (by omega) (by omega)) (by decide)
  have hm7_0 : s7.mem = s0.mem := hm7.trans (hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1)))))
  have hcs7 : ∀ r, IsCalleeSaved r → r ≠ .x1 → s7.getReg r = s0.getReg r := fun r hr h1 =>
    (hr7 r h1).trans ((hr6 r (s8m_cs_ne hr).2.2.2.2.2.2).trans ((hr5 r (s8m_cs_ne hr).2.2.2.2.2.1).trans
      ((hr4 r (s8m_cs_ne hr).2.2.2.2.1).trans ((hr3' r (s8m_cs_ne hr).2.2.2.1).trans
        ((hr2' r (s8m_cs_ne hr).2.2.1).trans (hr1 r (s8m_cs_ne hr).2.1))))))
  obtain ⟨sf, rf, hpf, hmf, hcsf, hQf⟩ := hcall.run s7 (base + 7) (ret_lt_pow64_of_small (by omega)) hp7 hx1
    ⟨by rw [hr7 .x10 (by decide), hr6 .x10 (by decide), hr5 .x10 (by decide), hr4 .x10 (by decide), hr3' .x10 (by decide), hr2' .x10 (by decide), hx10],
     by rw [hr7 .x11 (by decide), hr6 .x11 (by decide), hr5 .x11 (by decide), hr4 .x11 (by decide), hr3' .x11 (by decide), hx11, hr1 .x20 (by decide)],
     by rw [hr7 .x12 (by decide), hr6 .x12 (by decide), hr5 .x12 (by decide), hr4 .x12 (by decide), hx12, hr2' rLo hrLo.2, hr1 rLo hrLo.1],
     by rw [hr7 .x13 (by decide), hr6 .x13 (by decide), hr5 .x13 (by decide), hx13, hr3' rHi hrHi.2.2, hr2' rHi hrHi.2.1, hr1 rHi hrHi.1],
     by rw [hr7 .x14 (by decide), hr6 .x14 (by decide), hx14]; decide,
     by rw [hr7 .x15 (by decide), hx15]; decide⟩
    (hP_mem s0 s7 hm7_0.symm hP)
  have rpre := (((((r1.thenDo r2').thenDo r3').thenDo r4).thenDo r5).thenDo r6).thenDo r7
  refine ⟨sf, ((GuardedRunsLe.of_exact rpre).thenDo rf).mono (by omega) (by omega), hpf,
    fun a ha hn => by rw [hmf.rdW_eq ha hn]; unfold rdW MachineState.getMem; rw [hm7_0],
    fun r hr h1 => (hcsf r hr).trans (hcs7 r hr h1), hQf⟩

/-- **Verified Specification of `fpSweepPrimal16Code` (`44` instrs):** -/
theorem fpSweepPrimal16_spec {regions : MemoryRegions} {image : Image}
    {myBase sb k a cnt cyStep ret : Nat} {M : S8MidBases} {s0 : State}
    {Inv : Nat → State → Prop}
    (hslice : SliceAt image myBase (fpSweepPrimal16Code myBase M))
    (hM : M.SlicesOk image) (hmy : myBase + 44 < 2 ^ 17)
    (mem : Step0Mem regions image sb) (hacnt : a + cnt + 16 ≤ 65)
    (hret : 0x1000 + 4 * ret < 2 ^ 64)
    (hinv_mem : ∀ j s1 s2, s1.mem = s2.mem → Inv j s1 → Inv j s2)
    (hInv0 : ∀ s1, MemExcept s0 s1 (fun ad => InRange ad (sb + OFF_S0_STK + 320) (sb + OFF_S0_STK + 376)) → Inv 0 s1)
    (hstep : ∀ j < cnt,
      ∃ (Q1 Q2 : State → Prop) (c1 c2 c3 : Nat),
        c1 + c2 + c3 + 25 ≤ cyStep ∧
        CallStep regions image sb M.bLLL 320 c1 (Inv j) Q1
          (fun s => s.getReg .x10 = BitVec.ofNat 64 sb ∧ s.getReg .x11 = BitVec.ofNat 64 k ∧
            s.getReg .x12 = BitVec.ofNat 64 a ∧ s.getReg .x13 = BitVec.ofNat 64 (a + cnt + 16) ∧
            s.getReg .x14 = 0#64 ∧ s.getReg .x15 = 0#64) ∧
        CallStep regions image sb M.bPrimRaw 320 c2 Q1 Q2
          (fun s => s.getReg .x10 = BitVec.ofNat 64 sb ∧ s.getReg .x11 = BitVec.ofNat 64 k ∧
            s.getReg .x12 = BitVec.ofNat 64 (a + j) ∧ s.getReg .x13 = BitVec.ofNat 64 16) ∧
        CallStep regions image sb M.bSizeRedRng 320 c3 Q2 (Inv (j + 1))
          (fun s => s.getReg .x10 = BitVec.ofNat 64 sb ∧ s.getReg .x11 = BitVec.ofNat 64 k ∧
            s.getReg .x12 = BitVec.ofNat 64 (a + j) ∧ s.getReg .x13 = BitVec.ofNat 64 (a + j + 1)))
    (hpc : s0.pc = pcAt myBase) (hra : s0.getReg .x1 = pcAt ret)
    (hx10 : s0.getReg .x10 = BitVec.ofNat 64 sb) (hx11 : s0.getReg .x11 = BitVec.ofNat 64 k)
    (hx12 : s0.getReg .x12 = BitVec.ofNat 64 a) (hx13 : s0.getReg .x13 = BitVec.ofNat 64 cnt) :
    ∃ sf : State, GuardedRunsLe regions image s0 sf (cnt * cyStep + 50) (cnt * cyStep + 50) ∧
      sf.pc = pcAt ret ∧
      MemExcept s0 sf (S8WorkMod sb 376) ∧
      (∀ r, IsCalleeSaved r → sf.getReg r = s0.getReg r) ∧
      Inv cnt sf := by
  have hsb := mem.hsb_lt
  have hfl : ∀ t < 44, t < (fpSweepPrimal16Code myBase M).length := fun t ht => by rw [fpSweepPrimal16Code_length]; exact ht
  have hsl_pro : SliceAt image myBase (s8Pro6 320) :=
    hslice.of_subslice_eq (off := 0) (by rw [fpSweepPrimal16Code_length]; decide) rfl
  have hsl_epi : SliceAt image (myBase + 36) (s8Epi6 320) :=
    hslice.of_subslice_eq (off := 36) (by rw [fpSweepPrimal16Code_length]; decide) rfl
  have hsl_c1 : SliceAt image (myBase + 17)
      [ .base (.ADDI .x10 .x19 (0 : BitVec 12)), .base (.ADDI .x11 .x20 (0 : BitVec 12))
      , .base (.ADDI .x12 .x23 (0 : BitVec 12)), .base (.ADDI .x13 .x22 (16 : BitVec 12))
      , .base (.ADDI .x14 .x0 (0 : BitVec 12)), .base (.ADDI .x15 .x0 (0 : BitVec 12))
      , .base (.JAL .x1 (relJalOff (myBase + 17 + 6) M.bLLL)) ] :=
    hslice.of_subslice_eq (off := 17) (by rw [fpSweepPrimal16Code_length]; simp only [List.length_cons, List.length_nil]; decide)
      (by rw [show myBase + 17 + 6 = myBase + 23 by omega]; rfl)
  have hsl_c2 : SliceAt image (myBase + 24)
      [ .base (.ADDI .x10 .x19 (0 : BitVec 12)), .base (.ADDI .x11 .x20 (0 : BitVec 12))
      , .base (.ADDI .x12 .x21 (0 : BitVec 12)), .base (.ADDI .x13 .x0 (16 : BitVec 12))
      , .base (.JAL .x1 (relJalOff (myBase + 24 + 4) M.bPrimRaw)) ] :=
    hslice.of_subslice_eq (off := 24) (by rw [fpSweepPrimal16Code_length]; simp only [List.length_cons, List.length_nil]; decide)
      (by rw [show myBase + 24 + 4 = myBase + 28 by omega]; rfl)
  have hsl_c3 : SliceAt image (myBase + 29)
      [ .base (.ADDI .x10 .x19 (0 : BitVec 12)), .base (.ADDI .x11 .x20 (0 : BitVec 12))
      , .base (.ADDI .x12 .x21 (0 : BitVec 12)), .base (.ADDI .x13 .x21 (1 : BitVec 12))
      , .base (.JAL .x1 (relJalOff (myBase + 29 + 4) M.bSizeRedRng)) ] :=
    hslice.of_subslice_eq (off := 29) (by rw [fpSweepPrimal16Code_length]; simp only [List.length_cons, List.length_nil]; decide)
      (by rw [show myBase + 29 + 4 = myBase + 33 by omega]; rfl)
  obtain ⟨s1, r1, hp1, hm1, h18_1, h19_1, h20_1, h21_1, h22_1, hcs1, hsave1⟩ :=
    s8Pro6_spec hsl_pro mem (by decide) (by decide) hpc hra hx10 hx11 hx12 hx13
  obtain ⟨u1, ru1, hpu1, hmu1, h22_u1, hru1⟩ := step_add_ex (regions := regions) (fetch_of_slice hslice (k := 14) (hfl 14 (by decide)) hp1) hp1 (by decide)
  obtain ⟨u2, ru2, hpu2, hmu2, h23_u2, hru2⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 15) (hfl 15 (by decide)) hpu1) hpu1 (by decide)
  have hmu2_1 : u2.mem = s1.mem := hmu2.trans hmu1
  have h22_u2 : u2.getReg .x22 = BitVec.ofNat 64 (a + cnt) := by rw [hru2 .x22 (by decide), h22_u1, h21_1, h22_1, bv64_add]
  have h23_u2' : u2.getReg .x23 = BitVec.ofNat 64 a := by rw [h23_u2, hru1 .x21 (by decide), h21_1]
  have hloop : ∀ j ≤ cnt, ∃ st : State, GuardedRunsLe regions image u2 st (j * cyStep) (j * cyStep) ∧
      st.pc = pcAt (myBase + 16) ∧
      st.getReg .x18 = BitVec.ofNat 64 (sb + OFF_S0_STK) ∧ st.getReg .x19 = BitVec.ofNat 64 sb ∧
      st.getReg .x20 = BitVec.ofNat 64 k ∧ st.getReg .x21 = BitVec.ofNat 64 (a + j) ∧
      st.getReg .x22 = BitVec.ofNat 64 (a + cnt) ∧ st.getReg .x23 = BitVec.ofNat 64 a ∧
      (∀ r, IsCalleeSaved r → r ≠ .x1 → r ≠ .x18 → r ≠ .x19 → r ≠ .x20 → r ≠ .x21 → r ≠ .x22 → r ≠ .x23 →
        st.getReg r = s0.getReg r) ∧
      MemExcept u2 st (S8WorkMod sb 320) ∧ Inv j st := by
    intro j
    induction j with
    | zero =>
      intro _; refine ⟨u2, by rw [Nat.zero_mul]; exact GuardedRunsLe.zero _ _ _, hpu2,
        (hru2 .x18 (by decide)).trans ((hru1 .x18 (by decide)).trans h18_1),
        (hru2 .x19 (by decide)).trans ((hru1 .x19 (by decide)).trans h19_1),
        (hru2 .x20 (by decide)).trans ((hru1 .x20 (by decide)).trans h20_1),
        by rw [Nat.add_zero]; exact (hru2 .x21 (by decide)).trans ((hru1 .x21 (by decide)).trans h21_1),
        h22_u2, h23_u2',
        fun r hr h1 h18 h19 h20 h21 h22 h23 => (hru2 r h23).trans ((hru1 r h22).trans (hcs1 r hr h1 h18 h19 h20 h21 h22 h23)),
        MemExcept.refl _ _, hinv_mem 0 s1 u2 hmu2_1.symm (hInv0 s1 hm1)⟩
    | succ j ih =>
      intro hj
      obtain ⟨st, rt, hpt, h18t, h19t, h20t, h21t, h22t, h23t, hcst, hmt, hInvt⟩ := ih (by omega)
      obtain ⟨Q1, Q2, c1, c2, c3, hcy_le, hcall1, hcall2, hcall3⟩ := hstep j (by omega)
      obtain ⟨b0, rb0, hpb0, hmb0, hrb0⟩ := step_bgeu_nt_ex (regions := regions) (fetch_of_slice hslice (k := 16) (hfl 16 (by decide)) hpt) hpt
        (by rw [h21t, h22t, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]; omega)
      obtain ⟨sA, rA, hpA, hmA, hcsA, hQA⟩ := s8_exec_lll_addi2 hsl_c1 (by omega) (by have := hM.hbLLL; omega)
        ⟨by decide, by decide⟩ ⟨by decide, by decide, by decide⟩ (hinv_mem j)
        ⟨hcall1.q_mem, fun s rt' hrt hpc' hra' ⟨h10, h11, h12, h13, h14, h15⟩ hP =>
          hcall1.run s rt' hrt hpc' hra' ⟨h10.trans ((hrb0 .x19).trans h19t), h11.trans ((hrb0 .x20).trans h20t),
            h12.trans ((hrb0 .x23).trans h23t),
            by rw [h13, hrb0 .x22, h22t, show signExtend12 (16 : BitVec 12) = BitVec.ofNat 64 16 by decide, bv64_add], h14, h15⟩ hP⟩
        hpb0 (hinv_mem j st b0 hmb0.symm hInvt)
      have hcsA' : ∀ r, IsCalleeSaved r → r ≠ .x1 → sA.getReg r = st.getReg r := fun r hr h1 => (hcsA r hr h1).trans (hrb0 r)
      obtain ⟨sB, rB, hpB, hmB, hcsB, hQB⟩ := s8_exec_call4_addi hsl_c2 (by omega) (by have := hM.hbPrimRaw; omega)
        ⟨by decide, by decide⟩ ⟨by decide, by decide, by decide⟩ hcall1.q_mem
        ⟨hcall2.q_mem, fun s rt' hrt hpc' hra' ⟨h10, h11, h12, h13⟩ hP =>
          hcall2.run s rt' hrt hpc' hra' ⟨h10.trans ((hcsA' .x19 (by decide) (by decide)).trans h19t),
            h11.trans ((hcsA' .x20 (by decide) (by decide)).trans h20t),
            h12.trans ((hcsA' .x21 (by decide) (by decide)).trans h21t),
            by rw [h13, getReg_x0, BitVec.zero_add]; decide⟩ hP⟩
        hpA hQA
      have hcsB' : ∀ r, IsCalleeSaved r → r ≠ .x1 → sB.getReg r = st.getReg r := fun r hr h1 => (hcsB r hr h1).trans (hcsA' r hr h1)
      obtain ⟨sC, rC, hpC, hmC, hcsC, hQC⟩ := s8_exec_call4_addi hsl_c3 (by omega) (by have := hM.hbSizeRedR; omega)
        ⟨by decide, by decide⟩ ⟨by decide, by decide, by decide⟩ hcall2.q_mem
        ⟨hcall3.q_mem, fun s rt' hrt hpc' hra' ⟨h10, h11, h12, h13⟩ hP =>
          hcall3.run s rt' hrt hpc' hra' ⟨h10.trans ((hcsB' .x19 (by decide) (by decide)).trans h19t),
            h11.trans ((hcsB' .x20 (by decide) (by decide)).trans h20t),
            h12.trans ((hcsB' .x21 (by decide) (by decide)).trans h21t),
            by rw [h13, hcsB' .x21 (by decide) (by decide), h21t, show signExtend12 (1 : BitVec 12) = BitVec.ofNat 64 1 by decide, bv64_add]⟩ hP⟩
        hpB hQB
      have hcsC' : ∀ r, IsCalleeSaved r → r ≠ .x1 → sC.getReg r = st.getReg r := fun r hr h1 => (hcsC r hr h1).trans (hcsB' r hr h1)
      obtain ⟨d1, rd1, hpd1, hmd1, hx21_d1, hrd1⟩ := step_addi_nat_ex (regions := regions) (off := 1)
        (fetch_of_slice hslice (k := 34) (hfl 34 (by decide)) hpC) hpC (by decide)
        ((hcsC' .x21 (by decide) (by decide)).trans h21t) (by decide)
      obtain ⟨d2, rd2, hpd2, hmd2, hrd2⟩ := step_j_ex (regions := regions)
        (fetch_of_slice hslice (k := 35) (hfl 35 (by decide)) hpd1) hpd1 (s8m_pcAt_jl myBase (fromIdx := 35) (toIdx := 16) (by decide) (by decide))
      have hmd2_C : d2.mem = sC.mem := hmd2.trans hmd1
      have rstep := (((((GuardedRunsLe.of_exact rb0).thenDo rA).thenDo rB).thenDo rC).thenDo (GuardedRunsLe.of_exact (rd1.thenDo rd2)))
      have hcy_s : j * cyStep + (1 + (c1 + 7) + (c2 + 5) + (c3 + 5) + 2) ≤ (j + 1) * cyStep := by
        rw [Nat.add_mul, Nat.one_mul]; clear * - hcy_le; omega
      refine ⟨d2, (rt.thenDo rstep).mono hcy_s hcy_s, hpd2,
        (hrd2 .x18).trans ((hrd1 .x18 (by decide)).trans ((hcsC' .x18 (by decide) (by decide)).trans h18t)),
        (hrd2 .x19).trans ((hrd1 .x19 (by decide)).trans ((hcsC' .x19 (by decide) (by decide)).trans h19t)),
        (hrd2 .x20).trans ((hrd1 .x20 (by decide)).trans ((hcsC' .x20 (by decide) (by decide)).trans h20t)),
        by rw [hrd2 .x21, hx21_d1]; congr 1,
        (hrd2 .x22).trans ((hrd1 .x22 (by decide)).trans ((hcsC' .x22 (by decide) (by decide)).trans h22t)),
        (hrd2 .x23).trans ((hrd1 .x23 (by decide)).trans ((hcsC' .x23 (by decide) (by decide)).trans h23t)),
        fun r hr h1 h18 h19 h20 h21 h22 h23 => (hrd2 r).trans ((hrd1 r h21).trans ((hcsC' r hr h1).trans (hcst r hr h1 h18 h19 h20 h21 h22 h23))),
        fun ad had hn => by
          have h1 : rdW d2 ad = rdW sC ad := by unfold rdW MachineState.getMem; rw [hmd2_C]
          rw [h1, hmC.rdW_eq had hn, hmB.rdW_eq had hn, hmA.rdW_eq had hn]
          have h2 : rdW b0 ad = rdW st ad := by unfold rdW MachineState.getMem; rw [hmb0]
          rw [h2, hmt.rdW_eq had hn],
        hinv_mem (j + 1) sC d2 hmd2_C.symm hQC⟩
  obtain ⟨sE, rloop, hpE, h18E, _, _, h21E, h22E, _, hcsE, hmE, hInvE⟩ := hloop cnt le_rfl
  obtain ⟨e0, re0, hpe0, hme0, hre0⟩ := step_bgeu_taken_ex (regions := regions)
    (fetch_of_slice hslice (k := 16) (hfl 16 (by decide)) hpE) hpE (by rw [h21E, h22E]) (s8m_pcAt_br myBase (fromIdx := 16) (toIdx := 36) (by decide) (by decide))
  have hsave_e0 : ∀ i < 7, rdW e0 (sb + OFF_S0_STK + 320 + 8 * i) =
      match i with | 0 => pcAt ret | 1 => s0.getReg .x18 | 2 => s0.getReg .x19
                   | 3 => s0.getReg .x20 | 4 => s0.getReg .x21 | 5 => s0.getReg .x22 | _ => s0.getReg .x23 := fun i hi' => by
    have : rdW e0 (sb + OFF_S0_STK + 320 + 8 * i) = rdW sE (sb + OFF_S0_STK + 320 + 8 * i) := by unfold rdW MachineState.getMem; rw [hme0]
    rw [this, hmE.rdW_eq (by unfold OFF_S0_STK; omega) (by unfold S8WorkMod InRange OFF_S0_STK OFF_FP_TB OFF_BESTX; omega)]
    have : rdW u2 (sb + OFF_S0_STK + 320 + 8 * i) = rdW s1 (sb + OFF_S0_STK + 320 + 8 * i) := by unfold rdW MachineState.getMem; rw [hmu2_1]
    rw [this]; exact hsave1 i hi'
  obtain ⟨sf, repi, hpcf, hmf, hcsf⟩ := s8Epi6_spec hsl_epi mem (by decide) (by decide) hret hpe0
    ((hre0 .x18).trans h18E) hsave_e0
    (fun r hr h1 h18 h19 h20 h21 h22 h23 => (hre0 r).trans (hcsE r hr h1 h18 h19 h20 h21 h22 h23)) hra
  have hmf_E : sf.mem = sE.mem := hmf.trans hme0
  have rtot := ((((GuardedRunsLe.of_exact ((r1.thenDo ru1).thenDo ru2)).thenDo rloop).thenDo (GuardedRunsLe.of_exact re0)).thenDo (GuardedRunsLe.of_exact repi))
  have hcy_fin : 14 + 1 + 1 + cnt * cyStep + 1 + 8 ≤ cnt * cyStep + 50 := by
    clear * -; omega
  refine ⟨sf, rtot.mono hcy_fin hcy_fin, hpcf,
    fun ad had hn => by
      have : rdW sf ad = rdW sE ad := by unfold rdW MachineState.getMem; rw [hmf_E]
      rw [this, hmE.rdW_eq had (by unfold S8WorkMod InRange at hn ⊢; omega)]
      have : rdW u2 ad = rdW s1 ad := by unfold rdW MachineState.getMem; rw [hmu2_1]
      rw [this, hm1.rdW_eq had (by unfold S8WorkMod at hn; unfold InRange at hn ⊢; omega)],
    hcsf, hinv_mem cnt sE sf hmf_E.symm hInvE⟩

/-- **Verified Specification of `fpSweepDual16Code` (`39` instrs):** -/
theorem fpSweepDual16_spec {regions : MemoryRegions} {image : Image}
    {myBase sb k a cnt cyStep ret : Nat} {M : S8MidBases} {s0 : State}
    {Inv : Nat → State → Prop}
    (hslice : SliceAt image myBase (fpSweepDual16Code myBase M))
    (hM : M.SlicesOk image) (hmy : myBase + 39 < 2 ^ 17)
    (mem : Step0Mem regions image sb) (hacnt : a + cnt + 16 ≤ 65)
    (hret : 0x1000 + 4 * ret < 2 ^ 64)
    (hinv_mem : ∀ j s1 s2, s1.mem = s2.mem → Inv j s1 → Inv j s2)
    (hInv0 : ∀ s1, MemExcept s0 s1 (fun ad => InRange ad (sb + OFF_S0_STK + 320) (sb + OFF_S0_STK + 376)) → Inv 0 s1)
    (hstep : ∀ j < cnt,
      ∃ (Q1 : State → Prop) (c1 c2 : Nat),
        c1 + c2 + 20 ≤ cyStep ∧
        CallStep regions image sb M.bLLL 320 c1 (Inv j) Q1
          (fun s => s.getReg .x10 = BitVec.ofNat 64 sb ∧ s.getReg .x11 = BitVec.ofNat 64 k ∧
            s.getReg .x12 = BitVec.ofNat 64 a ∧ s.getReg .x13 = BitVec.ofNat 64 (a + cnt + 16) ∧
            s.getReg .x14 = 0#64 ∧ s.getReg .x15 = 0#64) ∧
        CallStep regions image sb M.bDualRaw 320 c2 Q1 (Inv (j + 1))
          (fun s => s.getReg .x10 = BitVec.ofNat 64 sb ∧ s.getReg .x11 = BitVec.ofNat 64 k ∧
            s.getReg .x12 = BitVec.ofNat 64 (a + (cnt - j)) ∧ s.getReg .x13 = BitVec.ofNat 64 16))
    (hpc : s0.pc = pcAt myBase) (hra : s0.getReg .x1 = pcAt ret)
    (hx10 : s0.getReg .x10 = BitVec.ofNat 64 sb) (hx11 : s0.getReg .x11 = BitVec.ofNat 64 k)
    (hx12 : s0.getReg .x12 = BitVec.ofNat 64 a) (hx13 : s0.getReg .x13 = BitVec.ofNat 64 cnt) :
    ∃ sf : State, GuardedRunsLe regions image s0 sf (cnt * cyStep + 50) (cnt * cyStep + 50) ∧
      sf.pc = pcAt ret ∧
      MemExcept s0 sf (S8WorkMod sb 376) ∧
      (∀ r, IsCalleeSaved r → sf.getReg r = s0.getReg r) ∧
      Inv cnt sf := by
  have hsb := mem.hsb_lt
  have hfl : ∀ t < 39, t < (fpSweepDual16Code myBase M).length := fun t ht => by rw [fpSweepDual16Code_length]; exact ht
  have hsl_pro : SliceAt image myBase (s8Pro6 320) :=
    hslice.of_subslice_eq (off := 0) (by rw [fpSweepDual16Code_length]; decide) rfl
  have hsl_epi : SliceAt image (myBase + 31) (s8Epi6 320) :=
    hslice.of_subslice_eq (off := 31) (by rw [fpSweepDual16Code_length]; decide) rfl
  have hsl_c1 : SliceAt image (myBase + 17)
      [ .base (.ADDI .x10 .x19 (0 : BitVec 12)), .base (.ADDI .x11 .x20 (0 : BitVec 12))
      , .base (.ADDI .x12 .x21 (0 : BitVec 12)), .base (.ADDI .x13 .x23 (0 : BitVec 12))
      , .base (.ADDI .x14 .x0 (0 : BitVec 12)), .base (.ADDI .x15 .x0 (0 : BitVec 12))
      , .base (.JAL .x1 (relJalOff (myBase + 17 + 6) M.bLLL)) ] :=
    hslice.of_subslice_eq (off := 17) (by rw [fpSweepDual16Code_length]; simp only [List.length_cons, List.length_nil]; decide)
      (by rw [show myBase + 17 + 6 = myBase + 23 by omega]; rfl)
  have hsl_c2 : SliceAt image (myBase + 24)
      [ .base (.ADDI .x10 .x19 (0 : BitVec 12)), .base (.ADDI .x11 .x20 (0 : BitVec 12))
      , .base (.ADDI .x12 .x22 (0 : BitVec 12)), .base (.ADDI .x13 .x0 (16 : BitVec 12))
      , .base (.JAL .x1 (relJalOff (myBase + 24 + 4) M.bDualRaw)) ] :=
    hslice.of_subslice_eq (off := 24) (by rw [fpSweepDual16Code_length]; simp only [List.length_cons, List.length_nil]; decide)
      (by rw [show myBase + 24 + 4 = myBase + 28 by omega]; rfl)
  obtain ⟨s1, r1, hp1, hm1, h18_1, h19_1, h20_1, h21_1, h22_1, hcs1, hsave1⟩ :=
    s8Pro6_spec hsl_pro mem (by decide) (by decide) hpc hra hx10 hx11 hx12 hx13
  obtain ⟨u1, ru1, hpu1, hmu1, h22_u1, hru1⟩ := step_add_ex (regions := regions) (fetch_of_slice hslice (k := 14) (hfl 14 (by decide)) hp1) hp1 (by decide)
  obtain ⟨u2, ru2, hpu2, hmu2, h23_u2, hru2⟩ := step_addi_ex (regions := regions) (fetch_of_slice hslice (k := 15) (hfl 15 (by decide)) hpu1) hpu1 (by decide)
  have hmu2_1 : u2.mem = s1.mem := hmu2.trans hmu1
  have h22_u2 : u2.getReg .x22 = BitVec.ofNat 64 (a + cnt) := by rw [hru2 .x22 (by decide), h22_u1, h21_1, h22_1, bv64_add]
  have h23_u2' : u2.getReg .x23 = BitVec.ofNat 64 (a + cnt + 16) := by
    rw [h23_u2, h22_u1, h21_1, h22_1, bv64_add, show signExtend12 (16 : BitVec 12) = BitVec.ofNat 64 16 by decide, bv64_add]
  have hloop : ∀ j ≤ cnt, ∃ st : State, GuardedRunsLe regions image u2 st (j * cyStep) (j * cyStep) ∧
      st.pc = pcAt (myBase + 16) ∧
      st.getReg .x18 = BitVec.ofNat 64 (sb + OFF_S0_STK) ∧ st.getReg .x19 = BitVec.ofNat 64 sb ∧
      st.getReg .x20 = BitVec.ofNat 64 k ∧ st.getReg .x21 = BitVec.ofNat 64 a ∧
      st.getReg .x22 = BitVec.ofNat 64 (a + (cnt - j)) ∧ st.getReg .x23 = BitVec.ofNat 64 (a + cnt + 16) ∧
      (∀ r, IsCalleeSaved r → r ≠ .x1 → r ≠ .x18 → r ≠ .x19 → r ≠ .x20 → r ≠ .x21 → r ≠ .x22 → r ≠ .x23 →
        st.getReg r = s0.getReg r) ∧
      MemExcept u2 st (S8WorkMod sb 320) ∧ Inv j st := by
    intro j
    induction j with
    | zero =>
      intro _; refine ⟨u2, by rw [Nat.zero_mul]; exact GuardedRunsLe.zero _ _ _, hpu2,
        (hru2 .x18 (by decide)).trans ((hru1 .x18 (by decide)).trans h18_1),
        (hru2 .x19 (by decide)).trans ((hru1 .x19 (by decide)).trans h19_1),
        (hru2 .x20 (by decide)).trans ((hru1 .x20 (by decide)).trans h20_1),
        (hru2 .x21 (by decide)).trans ((hru1 .x21 (by decide)).trans h21_1),
        by rw [Nat.sub_zero]; exact h22_u2, h23_u2',
        fun r hr h1 h18 h19 h20 h21 h22 h23 => (hru2 r h23).trans ((hru1 r h22).trans (hcs1 r hr h1 h18 h19 h20 h21 h22 h23)),
        MemExcept.refl _ _, hinv_mem 0 s1 u2 hmu2_1.symm (hInv0 s1 hm1)⟩
    | succ j ih =>
      intro hj
      obtain ⟨st, rt, hpt, h18t, h19t, h20t, h21t, h22t, h23t, hcst, hmt, hInvt⟩ := ih (by omega)
      obtain ⟨Q1, c1, c2, hcy_le, hcall1, hcall2⟩ := hstep j (by omega)
      obtain ⟨b0, rb0, hpb0, hmb0, hrb0⟩ := step_bgeu_nt_ex (regions := regions) (fetch_of_slice hslice (k := 16) (hfl 16 (by decide)) hpt) hpt
        (by rw [h21t, h22t, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]; omega)
      obtain ⟨sA, rA, hpA, hmA, hcsA, hQA⟩ := s8_exec_lll_addi2 hsl_c1 (by omega) (by have := hM.hbLLL; omega)
        ⟨by decide, by decide⟩ ⟨by decide, by decide, by decide⟩ (hinv_mem j)
        ⟨hcall1.q_mem, fun s rt' hrt hpc' hra' ⟨h10, h11, h12, h13, h14, h15⟩ hP =>
          hcall1.run s rt' hrt hpc' hra' ⟨h10.trans ((hrb0 .x19).trans h19t), h11.trans ((hrb0 .x20).trans h20t),
            h12.trans ((hrb0 .x21).trans h21t),
            by rw [h13, hrb0 .x23, h23t, show signExtend12 (0 : BitVec 12) = 0#64 by decide, BitVec.add_zero], h14, h15⟩ hP⟩
        hpb0 (hinv_mem j st b0 hmb0.symm hInvt)
      have hcsA' : ∀ r, IsCalleeSaved r → r ≠ .x1 → sA.getReg r = st.getReg r := fun r hr h1 => (hcsA r hr h1).trans (hrb0 r)
      obtain ⟨sB, rB, hpB, hmB, hcsB, hQB⟩ := s8_exec_call4_addi hsl_c2 (by omega) (by have := hM.hbDualRaw; omega)
        ⟨by decide, by decide⟩ ⟨by decide, by decide, by decide⟩ hcall1.q_mem
        ⟨hcall2.q_mem, fun s rt' hrt hpc' hra' ⟨h10, h11, h12, h13⟩ hP =>
          hcall2.run s rt' hrt hpc' hra' ⟨h10.trans ((hcsA' .x19 (by decide) (by decide)).trans h19t),
            h11.trans ((hcsA' .x20 (by decide) (by decide)).trans h20t),
            h12.trans ((hcsA' .x22 (by decide) (by decide)).trans h22t),
            by rw [h13, getReg_x0, BitVec.zero_add]; decide⟩ hP⟩
        hpA hQA
      have hcsB' : ∀ r, IsCalleeSaved r → r ≠ .x1 → sB.getReg r = st.getReg r := fun r hr h1 => (hcsB r hr h1).trans (hcsA' r hr h1)
      obtain ⟨d1, rd1, hpd1, hmd1, hx22_d1, hrd1⟩ := step_addi_ex (regions := regions)
        (fetch_of_slice hslice (k := 29) (hfl 29 (by decide)) hpB) hpB (by decide)
      obtain ⟨d2, rd2, hpd2, hmd2, hrd2⟩ := step_j_ex (regions := regions)
        (fetch_of_slice hslice (k := 30) (hfl 30 (by decide)) hpd1) hpd1 (s8m_pcAt_jl myBase (fromIdx := 30) (toIdx := 16) (by decide) (by decide))
      have hmd2_B : d2.mem = sB.mem := hmd2.trans hmd1
      have hx22_d2 : d2.getReg .x22 = BitVec.ofNat 64 (a + (cnt - (j + 1))) := by
        rw [hrd2 .x22, hx22_d1, hcsB' .x22 (by decide) (by decide), h22t]
        have hsub := bv64_sub_one (a := a + (cnt - j)) (by omega) (by omega)
        rw [show a + (cnt - j) - 1 = a + (cnt - (j + 1)) by omega] at hsub
        exact hsub
      have rstep := ((((GuardedRunsLe.of_exact rb0).thenDo rA).thenDo rB).thenDo (GuardedRunsLe.of_exact (rd1.thenDo rd2)))
      have hcy_s : j * cyStep + (1 + (c1 + 7) + (c2 + 5) + 2) ≤ (j + 1) * cyStep := by
        rw [Nat.add_mul, Nat.one_mul]; clear * - hcy_le; omega
      refine ⟨d2, (rt.thenDo rstep).mono hcy_s hcy_s, hpd2,
        (hrd2 .x18).trans ((hrd1 .x18 (by decide)).trans ((hcsB' .x18 (by decide) (by decide)).trans h18t)),
        (hrd2 .x19).trans ((hrd1 .x19 (by decide)).trans ((hcsB' .x19 (by decide) (by decide)).trans h19t)),
        (hrd2 .x20).trans ((hrd1 .x20 (by decide)).trans ((hcsB' .x20 (by decide) (by decide)).trans h20t)),
        (hrd2 .x21).trans ((hrd1 .x21 (by decide)).trans ((hcsB' .x21 (by decide) (by decide)).trans h21t)),
        hx22_d2,
        (hrd2 .x23).trans ((hrd1 .x23 (by decide)).trans ((hcsB' .x23 (by decide) (by decide)).trans h23t)),
        fun r hr h1 h18 h19 h20 h21 h22 h23 => (hrd2 r).trans ((hrd1 r h22).trans ((hcsB' r hr h1).trans (hcst r hr h1 h18 h19 h20 h21 h22 h23))),
        fun ad had hn => by
          have h1 : rdW d2 ad = rdW sB ad := by unfold rdW MachineState.getMem; rw [hmd2_B]
          rw [h1, hmB.rdW_eq had hn, hmA.rdW_eq had hn]
          have h2 : rdW b0 ad = rdW st ad := by unfold rdW MachineState.getMem; rw [hmb0]
          rw [h2, hmt.rdW_eq had hn],
        hinv_mem (j + 1) sB d2 hmd2_B.symm hQB⟩
  obtain ⟨sE, rloop, hpE, h18E, _, _, h21E, h22E, _, hcsE, hmE, hInvE⟩ := hloop cnt le_rfl
  obtain ⟨e0, re0, hpe0, hme0, hre0⟩ := step_bgeu_taken_ex (regions := regions)
    (fetch_of_slice hslice (k := 16) (hfl 16 (by decide)) hpE) hpE
    (by rw [h21E, h22E, Nat.sub_self, Nat.add_zero]) (s8m_pcAt_br myBase (fromIdx := 16) (toIdx := 31) (by decide) (by decide))
  have hsave_e0 : ∀ i < 7, rdW e0 (sb + OFF_S0_STK + 320 + 8 * i) =
      match i with | 0 => pcAt ret | 1 => s0.getReg .x18 | 2 => s0.getReg .x19
                   | 3 => s0.getReg .x20 | 4 => s0.getReg .x21 | 5 => s0.getReg .x22 | _ => s0.getReg .x23 := fun i hi' => by
    have : rdW e0 (sb + OFF_S0_STK + 320 + 8 * i) = rdW sE (sb + OFF_S0_STK + 320 + 8 * i) := by unfold rdW MachineState.getMem; rw [hme0]
    rw [this, hmE.rdW_eq (by unfold OFF_S0_STK; omega) (by unfold S8WorkMod InRange OFF_S0_STK OFF_FP_TB OFF_BESTX; omega)]
    have : rdW u2 (sb + OFF_S0_STK + 320 + 8 * i) = rdW s1 (sb + OFF_S0_STK + 320 + 8 * i) := by unfold rdW MachineState.getMem; rw [hmu2_1]
    rw [this]; exact hsave1 i hi'
  obtain ⟨sf, repi, hpcf, hmf, hcsf⟩ := s8Epi6_spec hsl_epi mem (by decide) (by decide) hret hpe0
    ((hre0 .x18).trans h18E) hsave_e0
    (fun r hr h1 h18 h19 h20 h21 h22 h23 => (hre0 r).trans (hcsE r hr h1 h18 h19 h20 h21 h22 h23)) hra
  have hmf_E : sf.mem = sE.mem := hmf.trans hme0
  have rtot := ((((GuardedRunsLe.of_exact ((r1.thenDo ru1).thenDo ru2)).thenDo rloop).thenDo (GuardedRunsLe.of_exact re0)).thenDo (GuardedRunsLe.of_exact repi))
  have hcy_fin : 14 + 1 + 1 + cnt * cyStep + 1 + 8 ≤ cnt * cyStep + 50 := by
    clear * -; omega
  refine ⟨sf, rtot.mono hcy_fin hcy_fin, hpcf,
    fun ad had hn => by
      have : rdW sf ad = rdW sE ad := by unfold rdW MachineState.getMem; rw [hmf_E]
      rw [this, hmE.rdW_eq had (by unfold S8WorkMod InRange at hn ⊢; omega)]
      have : rdW u2 ad = rdW s1 ad := by unfold rdW MachineState.getMem; rw [hmu2_1]
      rw [this, hm1.rdW_eq had (by unfold S8WorkMod at hn; unfold InRange at hn ⊢; omega)],
    hcsf, hinv_mem cnt sE sf hmf_E.symm hInvE⟩

end Submission.Step0
