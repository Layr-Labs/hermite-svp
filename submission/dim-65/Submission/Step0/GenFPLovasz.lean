import Submission.Step0.GenFPLLLSub

/-!
# Relocatable `0.99-LLL` Fixed-Point Lovász Test (`GenFPLovasz`)

100% relocatable over `(regions, image, myBase)` via `SliceAt`, `Step0LeafBases`, and `Step0Mem`,
preserving ALL `IsCalleeSaved` registers, zero hardcoded PCs, zero bare `by simp`.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace Submission.Step0

open HermiteSVP.Riscv HermiteSVP.RiscvCandidate RiscvZkvm.Rv64 RiscvZkvm.Interpreter
open Submission.Common

private theorem lov_cs_notTemp {r : Reg} (h : IsCalleeSaved r) : IsNotTemp r := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem lov_cs_mulPres {r : Reg} (h : IsCalleeSaved r) : MulPreserved r := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem lov_lui_053 : ((BitVec.ofNat 20 0x053).zeroExtend 32 <<< 12).signExtend 64 = BitVec.ofNat 64 OFF_D := by decide
private theorem lov_lui_055 : ((BitVec.ofNat 20 0x055).zeroExtend 32 <<< 12).signExtend 64 = BitVec.ofNat 64 OFF_R_ROW := by decide
private theorem lov_lui_057 : ((BitVec.ofNat 20 0x057).zeroExtend 32 <<< 12).signExtend 64 = BitVec.ofNat 64 OFF_MU_ROW := by decide
private theorem lov_lui_0B0 : ((BitVec.ofNat 20 0x0B0).zeroExtend 32 <<< 12).signExtend 64 = BitVec.ofNat 64 OFF_DIVTMP := by decide

-- =====================================================================
-- Section 3: `fpLovaszTestCode` (65 instrs)
-- =====================================================================

/-- Modified region of `fpLovaszTestCode`: `DIVTMP[0..48)` and `FP_TB[0..10*112)`. -/
def LovTestMod (sb a : Nat) : Prop :=
  (sb + OFF_DIVTMP ≤ a ∧ a < sb + OFF_DIVTMP + 48) ∨
  (fpSlotAddr sb 0 ≤ a ∧ a < fpSlotAddr sb 10)

/-- Relocatable `0.99-LLL` fixed-point Lovász test (65 instrs):
computes `mu_sq = MU_row[i-1]^2 / 2^384`, `mu_sq_D = (mu_sq * D[i-1]) / 2^384`,
`sum = R_row[i] + mu_sq_D`, `lhs = 100 * sum`, `rhs = 99 * D[i-1]`,
and returns `a0 = 1#64` iff `lhs < rhs` (swap), else `0#64` (pass).
Args: `x10 = sb`, `x11 = i` (`1 ≤ i < 65`), `x1 = pcAt ret`. Preserves ALL `IsCalleeSaved`! -/
def fpLovaszTestCode (myBase : Nat) (B : Step0LeafBases) : List Instruction :=
  -- Save ra, x18..x22 at sb + OFF_DIVTMP + 0..40 (0..7)
  [ .base (.LUI  .x5  (BitVec.ofNat 20 0x0B0))                -- 0:  OFF_DIVTMP
  , .base (.ADD  .x5  .x10 .x5)                               -- 1:  sb + OFF_DIVTMP
  , .base (.SD   .x5  .x1  (0 : BitVec 12))                   -- 2:  ra
  , .base (.SD   .x5  .x18 (8 : BitVec 12))                   -- 3:  x18
  , .base (.SD   .x5  .x19 (16 : BitVec 12))                  -- 4:  x19
  , .base (.SD   .x5  .x20 (24 : BitVec 12))                  -- 5:  x20
  , .base (.SD   .x5  .x21 (32 : BitVec 12))                  -- 6:  x21
  , .base (.SD   .x5  .x22 (40 : BitVec 12))                  -- 7:  x22
  -- Setup pointers: x18 = sb, x19 = fpSlotAddr sb 0, x20 = muRowAddr sb (i-1), x21 = dEntryAddr sb (i-1), x22 = rRowAddr sb i (8..23)
  , .base (.ADDI .x18 .x10 (0 : BitVec 12))                   -- 8:  x18 = sb
  , .base (.ADDI .x19 .x10 (256 : BitVec 12))                 -- 9:  x19 = sb + OFF_FP_TB = slot 0
  , .base (.ADDI .x5  .x11 (BitVec.ofInt 12 (-1)))            -- 10: i - 1
  , .base (.ADDI .x6  .x0  (112 : BitVec 12))                 -- 11: 112
  , .base (.MUL  .x5  .x5  .x6)                               -- 12: 112 * (i - 1)
  , .base (.LUI  .x20 (BitVec.ofNat 20 0x057))                -- 13: OFF_MU_ROW
  , .base (.ADD  .x20 .x18 .x20)                              -- 14: sb + OFF_MU_ROW
  , .base (.ADD  .x20 .x20 .x5)                               -- 15: x20 = muRowAddr sb (i - 1)
  , .base (.LUI  .x21 (BitVec.ofNat 20 0x053))                -- 16: OFF_D
  , .base (.ADD  .x21 .x18 .x21)                              -- 17: sb + OFF_D
  , .base (.ADD  .x21 .x21 .x5)                               -- 18: x21 = dEntryAddr sb (i - 1)
  , .base (.LUI  .x22 (BitVec.ofNat 20 0x055))                -- 19: OFF_R_ROW
  , .base (.ADD  .x22 .x18 .x22)                              -- 20: sb + OFF_R_ROW
  , .base (.ADD  .x22 .x22 .x5)                               -- 21: rRowAddr sb (i - 1)
  , .base (.ADDI .x22 .x22 (112 : BitVec 12))                 -- 22: x22 = rRowAddr sb i
  -- Step 1: slot 0..1 = MU_row[i-1]^2 -> mu_sq at slot 0 + 48 (23..27)
  , .base (.ADDI .x10 .x19 (0 : BitVec 12))                   -- 23: slot 0
  , .base (.ADDI .x11 .x20 (0 : BitVec 12))                   -- 24: MU_row[i-1]
  , .base (.ADDI .x12 .x20 (0 : BitVec 12))                   -- 25: MU_row[i-1]
  , .base (.ADDI .x13 .x0  (14 : BitVec 12))                  -- 26: L = 14
  , .base (.JAL  .x1  (relJalOff (myBase + 27) B.bMulS))      -- 27: biMulS
  -- Step 2: slot 2..3 = mu_sq * D[i-1] -> mu_sq_D at slot 2 + 48 (28..32)
  , .base (.ADDI .x10 .x19 (224 : BitVec 12))                 -- 28: slot 2
  , .base (.ADDI .x11 .x19 (48 : BitVec 12))                  -- 29: slot 0 + 48 (mu_sq)
  , .base (.ADDI .x12 .x21 (0 : BitVec 12))                   -- 30: D[i-1]
  , .base (.ADDI .x13 .x0  (14 : BitVec 12))                  -- 31: L = 14
  , .base (.JAL  .x1  (relJalOff (myBase + 32) B.bMulS))      -- 32: biMulS
  -- Step 3: slot 4 = R_row[i] + mu_sq_D (33..37)
  , .base (.ADDI .x10 .x19 (448 : BitVec 12))                 -- 33: slot 4
  , .base (.ADDI .x11 .x22 (0 : BitVec 12))                   -- 34: R_row[i]
  , .base (.ADDI .x12 .x19 (272 : BitVec 12))                 -- 35: slot 2 + 48 (mu_sq_D)
  , .base (.ADDI .x13 .x0  (14 : BitVec 12))                  -- 36: L = 14
  , .base (.JAL  .x1  (relJalOff (myBase + 37) B.bAdd))       -- 37: biAdd
  -- Step 4: slot 5 = 100, slot 6..7 = 100 * sum (38..47)
  , .base (.ADDI .x10 .x19 (560 : BitVec 12))                 -- 38: slot 5
  , .base (.ADDI .x11 .x0  (14 : BitVec 12))                  -- 39: L = 14
  , .base (.JAL  .x1  (relJalOff (myBase + 40) B.bZero))      -- 40: biZero(slot 5, 14)
  , .base (.ADDI .x5  .x0  (100 : BitVec 12))                 -- 41: 100
  , .base (.SD   .x19 .x5  (560 : BitVec 12))                 -- 42: slot5[0] = 100
  , .base (.ADDI .x10 .x19 (672 : BitVec 12))                 -- 43: slot 6
  , .base (.ADDI .x11 .x19 (560 : BitVec 12))                 -- 44: slot 5 (= 100)
  , .base (.ADDI .x12 .x19 (448 : BitVec 12))                 -- 45: slot 4 (= sum)
  , .base (.ADDI .x13 .x0  (14 : BitVec 12))                  -- 46: L = 14
  , .base (.JAL  .x1  (relJalOff (myBase + 47) B.bMulS))      -- 47: biMulS -> lhs in slot 6
  -- Step 5: slot 5 = 99, slot 8..9 = 99 * D[i-1] (48..54)
  , .base (.ADDI .x5  .x0  (99 : BitVec 12))                  -- 48: 99
  , .base (.SD   .x19 .x5  (560 : BitVec 12))                 -- 49: slot5[0] = 99
  , .base (.ADDI .x10 .x19 (896 : BitVec 12))                 -- 50: slot 8
  , .base (.ADDI .x11 .x19 (560 : BitVec 12))                 -- 51: slot 5 (= 99)
  , .base (.ADDI .x12 .x21 (0 : BitVec 12))                   -- 52: D[i-1]
  , .base (.ADDI .x13 .x0  (14 : BitVec 12))                  -- 53: L = 14
  , .base (.JAL  .x1  (relJalOff (myBase + 54) B.bMulS))      -- 54: biMulS -> rhs in slot 8
  -- Step 6: biCmpS(slot 6, slot 8, 14) -> x10 = 1 iff lhs < rhs (55..59)
  , .base (.ADDI .x10 .x19 (672 : BitVec 12))                 -- 55: slot 6 (lhs)
  , .base (.ADDI .x11 .x19 (896 : BitVec 12))                 -- 56: slot 8 (rhs)
  , .base (.ADDI .x12 .x0  (14 : BitVec 12))                  -- 57: L = 14
  , .base (.JAL  .x1  (relJalOff (myBase + 58) B.bCmpS))      -- 58: biCmpS
  , .base (.SLT  .x10 .x10 .x0)                               -- 59: 1 iff cmp < 0
  -- Epilogue (60..68): restore ra, x18..x22 & ret
  , .base (.LUI  .x5  (BitVec.ofNat 20 0x0B0))                -- 60: OFF_DIVTMP
  , .base (.ADD  .x5  .x18 .x5)                               -- 61: sb + OFF_DIVTMP
  , .base (.LD   .x1  .x5  (0 : BitVec 12))                   -- 62: ra
  , .base (.LD   .x22 .x5  (40 : BitVec 12))                  -- 63: x22
  , .base (.LD   .x21 .x5  (32 : BitVec 12))                  -- 64: x21
  , .base (.LD   .x20 .x5  (24 : BitVec 12))                  -- 65: x20
  , .base (.LD   .x19 .x5  (16 : BitVec 12))                  -- 66: x19
  , .base (.LD   .x18 .x5  (8 : BitVec 12))                   -- 67: x18
  , .base (.JALR .x0  .x1  (0 : BitVec 12))                   -- 68: ret
  ]

theorem fpLovaszTestCode_len (myBase : Nat) (B : Step0LeafBases) :
    (fpLovaszTestCode myBase B).length = 69 := rfl

private theorem getS_small_const {s : State} {p c : Nat} (hc : c < 2 ^ 63)
    (h0 : rdW s (p + 8 * 0) = BitVec.ofNat 64 c)
    (hhi : ∀ j, 1 ≤ j → j < 14 → rdW s (p + 8 * j) = 0#64) :
    getS s p 14 = (c : Int) := by
  have hu : getU s p 14 = c := by
    have h1 : ∀ m, 1 ≤ m → m ≤ 14 → getU s p m = c := by
      intro m hm1 hm14
      induction m with
      | zero => omega
      | succ m ih =>
        rw [getU_succ]
        cases m with
        | zero =>
          rw [getU_zero, Nat.mul_zero, Nat.pow_zero, Nat.mul_one, Nat.zero_add, h0, bv64_toNat_eq (by omega)]
        | succ m' =>
          rw [ih (by omega) (by omega), hhi (m' + 1) (by omega) (by omega),
              show (0#64).toNat = 0 from rfl, Nat.zero_mul, Nat.add_zero]
    exact h1 14 (by decide) le_rfl
  rw [getS_eq_getU_sub_sign s p 14 (by decide), hhi 13 (by decide) (by decide),
      show (0#64).toNat = 0 from rfl, if_pos (by decide), Int.sub_zero, hu]

private theorem slt_cmpValS_zero (a b : Int) :
    (if (cmpValS a b).slt 0#64 = true then 1#64 else 0#64) =
      if a < b then 1#64 else 0#64 := by
  unfold cmpValS
  by_cases hlt : a < b
  · simp only [hlt, ↓reduceIte]; decide
  · simp only [hlt, ↓reduceIte]
    by_cases heq : a = b
    · simp only [heq, ↓reduceIte]; decide
    · simp only [heq, ↓reduceIte]; decide

/-- Complete relocatable specification of `fpLovaszTestCode` (69 instrs). -/
theorem fpLovaszTest_spec {regions : MemoryRegions} {image : Image}
    {myBase sb i ret : Nat} {B : Step0LeafBases} {s0 : State}
    (hslice : SliceAt image myBase (fpLovaszTestCode myBase B))
    (hB : B.SlicesOk image) (hmy : myBase + 69 < 2 ^ 17)
    (mem : Step0Mem regions image sb) (hi1 : 1 ≤ i) (hi65 : i < 65)
    (hret : 0x1000 + 4 * ret < 2 ^ 64)
    (hmu_sq_fit : let m := getS s0 (muRowAddr sb (i - 1)) 14;
      -(2 ^ 895 : Int) ≤ (m * m) / (2 : Int) ^ 384 ∧ (m * m) / (2 : Int) ^ 384 < 2 ^ 895)
    (hmuD_fit : let m := getS s0 (muRowAddr sb (i - 1)) 14;
      let d := getS s0 (dEntryAddr sb (i - 1)) 14;
      -(2 ^ 895 : Int) ≤ (((m * m) / (2 : Int) ^ 384) * d) / (2 : Int) ^ 384 ∧
        (((m * m) / (2 : Int) ^ 384) * d) / (2 : Int) ^ 384 < 2 ^ 895)
    (hsum_fit : let m := getS s0 (muRowAddr sb (i - 1)) 14;
      let d := getS s0 (dEntryAddr sb (i - 1)) 14;
      let r := getS s0 (rRowAddr sb i) 14;
      let s := r + (((m * m) / (2 : Int) ^ 384) * d) / (2 : Int) ^ 384;
      -(2 ^ 895 : Int) ≤ s ∧ s < 2 ^ 895 ∧
      -(2 ^ 895 : Int) ≤ 100 * s ∧ 100 * s < 2 ^ 895 ∧
      -(2 ^ 895 : Int) ≤ 99 * d ∧ 99 * d < 2 ^ 895)
    (hpc : s0.pc = pcAt myBase) (hra : s0.getReg .x1 = pcAt ret)
    (hx10 : s0.getReg .x10 = BitVec.ofNat 64 sb)
    (hx11 : s0.getReg .x11 = BitVec.ofNat 64 i) :
    ∃ sf : State, GuardedRunsLe regions image s0 sf 32000 32000 ∧
      sf.pc = pcAt ret ∧
      MemExcept s0 sf (LovTestMod sb) ∧
      (∀ r, IsCalleeSaved r → sf.getReg r = s0.getReg r) ∧
      sf.getReg .x10 =
        let m := getS s0 (muRowAddr sb (i - 1)) 14
        let d := getS s0 (dEntryAddr sb (i - 1)) 14
        let r := getS s0 (rRowAddr sb i) 14
        if 100 * (r + (((m * m) / (2 : Int) ^ 384) * d) / (2 : Int) ^ 384) < 99 * d
        then 1#64 else 0#64 := by
  have hfl : ∀ k < 69, k < (fpLovaszTestCode myBase B).length := fun k hk => by rw [fpLovaszTestCode_len]; exact hk
  have hsb_lt := mem.hsb_lt
  have hpc0 : s0.pc = pcAt (myBase + 0) := hpc
  have hdt_buf : BufOk regions image (sb + OFF_DIVTMP) 6 true :=
    mem.sub_bufOk (by unfold OFF_DIVTMP; omega) (by unfold OFF_DIVTMP REGION_AB_BYTES; omega)
  have hsl_ok : ∀ idx len, idx + len ≤ 21 → BufOk regions image (fpSlotAddr sb idx) (14 * len) true := fun idx len hle => by
    have h := mem.sub_bufOk (byteOff := OFF_FP_TB + 112 * idx) (words := 14 * len)
      (by unfold OFF_FP_TB; omega) (by unfold OFF_FP_TB REGION_AB_BYTES; omega)
    rwa [show sb + (OFF_FP_TB + 112 * idx) = fpSlotAddr sb idx by unfold fpSlotAddr; omega] at h
  -- Prologue 0..7
  obtain ⟨p0, rp0, hpcp0, hmp0, hx5_p0, hrp0⟩ := step_lui_ex (regions := regions) (fetch_of_slice hslice (k := 0) (hfl 0 (by decide)) hpc0) hpc0 (by decide)
  obtain ⟨p1, rp1, hpcp1, hmp1, hx5_p1, hrp1⟩ := step_add_ex (regions := regions) (fetch_of_slice hslice (k := 1) (hfl 1 (by decide)) hpcp0) hpcp0 (by decide)
  have h5_p1 : p1.getReg .x5 = BitVec.ofNat 64 (sb + OFF_DIVTMP) := by
    rw [hx5_p1, hrp0 .x10 (by decide), hx10, hx5_p0, lov_lui_0B0, bv64_add]
  have ha_dt : ∀ off : Nat, off ≤ 40 → off % 8 = 0 →
      BitVec.ofNat 64 (sb + OFF_DIVTMP) + signExtend12 (BitVec.ofNat 12 off) =
        BitVec.ofNat 64 (sb + OFF_DIVTMP + 8 * (off / 8)) := fun off ho ha => by
    have hse : signExtend12 (BitVec.ofNat 12 off) = BitVec.ofNat 64 off := by
      have : off = 0 ∨ off = 8 ∨ off = 16 ∨ off = 24 ∨ off = 32 ∨ off = 40 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    rw [hse, bv64_add, show 8 * (off / 8) = off by omega]
  obtain ⟨s1, r1, hpc1, hw1, hf1, hr1⟩ := step_sd_buf_ex (regions := regions) (i := 0) (fetch_of_slice hslice (k := 2) (hfl 2 (by decide)) hpcp1) hpcp1 hdt_buf (by decide) (by rw [h5_p1]; exact ha_dt 0 (by decide) (by decide))
  obtain ⟨s2, r2, hpc2, hw2, hf2, hr2⟩ := step_sd_buf_ex (regions := regions) (i := 1) (fetch_of_slice hslice (k := 3) (hfl 3 (by decide)) hpc1) hpc1 hdt_buf (by decide) (by rw [hr1 .x5, h5_p1]; exact ha_dt 8 (by decide) (by decide))
  obtain ⟨s3, r3, hpc3, hw3, hf3, hr3⟩ := step_sd_buf_ex (regions := regions) (i := 2) (fetch_of_slice hslice (k := 4) (hfl 4 (by decide)) hpc2) hpc2 hdt_buf (by decide) (by rw [hr2 .x5, hr1 .x5, h5_p1]; exact ha_dt 16 (by decide) (by decide))
  obtain ⟨s4, r4, hpc4, hw4, hf4, hr4⟩ := step_sd_buf_ex (regions := regions) (i := 3) (fetch_of_slice hslice (k := 5) (hfl 5 (by decide)) hpc3) hpc3 hdt_buf (by decide) (by rw [hr3 .x5, hr2 .x5, hr1 .x5, h5_p1]; exact ha_dt 24 (by decide) (by decide))
  obtain ⟨s5, r5, hpc5, hw5, hf5, hr5⟩ := step_sd_buf_ex (regions := regions) (i := 4) (fetch_of_slice hslice (k := 6) (hfl 6 (by decide)) hpc4) hpc4 hdt_buf (by decide) (by rw [hr4 .x5, hr3 .x5, hr2 .x5, hr1 .x5, h5_p1]; exact ha_dt 32 (by decide) (by decide))
  obtain ⟨s6, r6, hpc6, hw6, hf6, hr6⟩ := step_sd_buf_ex (regions := regions) (i := 5) (fetch_of_slice hslice (k := 7) (hfl 7 (by decide)) hpc5) hpc5 hdt_buf (by decide) (by rw [hr5 .x5, hr4 .x5, hr3 .x5, hr2 .x5, hr1 .x5, h5_p1]; exact ha_dt 40 (by decide) (by decide))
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
  -- Setup 8..22
  obtain ⟨u1, ru1, hpcu1, hmu1, hx18_1, hru1⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 8) (hfl 8 (by decide)) hpc6) hpc6 (by decide)
  obtain ⟨u2, ru2, hpcu2, hmu2, hx19_2, hru2⟩ := step_addi_nat_ex (regions := regions) (off := 256) (fetch_of_slice hslice (k := 9) (hfl 9 (by decide)) hpcu1) hpcu1 (by decide) (by rw [hru1 .x10 (by decide), hr_s6 .x10 (by decide), hx10]) (by decide)
  obtain ⟨u3, ru3, hpcu3, hmu3, hx5_3, hru3⟩ := step_addi_ex (regions := regions) (fetch_of_slice hslice (k := 10) (hfl 10 (by decide)) hpcu2) hpcu2 (by decide)
  obtain ⟨u4, ru4, hpcu4, hmu4, hx6_4, hru4⟩ := step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 11) (hfl 11 (by decide)) hpcu3) hpcu3 (by decide)
  obtain ⟨u5, ru5, hpcu5, hmu5, hx5_5, hru5⟩ := step_mul_ex (regions := regions) (fetch_of_slice hslice (k := 12) (hfl 12 (by decide)) hpcu4) hpcu4 (by decide)
  obtain ⟨u6, ru6, hpcu6, hmu6, hx20_6, hru6⟩ := step_lui_ex (regions := regions) (fetch_of_slice hslice (k := 13) (hfl 13 (by decide)) hpcu5) hpcu5 (by decide)
  obtain ⟨u7, ru7, hpcu7, hmu7, hx20_7, hru7⟩ := step_add_ex (regions := regions) (fetch_of_slice hslice (k := 14) (hfl 14 (by decide)) hpcu6) hpcu6 (by decide)
  obtain ⟨u8, ru8, hpcu8, hmu8, hx20_8, hru8⟩ := step_add_ex (regions := regions) (fetch_of_slice hslice (k := 15) (hfl 15 (by decide)) hpcu7) hpcu7 (by decide)
  obtain ⟨u9, ru9, hpcu9, hmu9, hx21_9, hru9⟩ := step_lui_ex (regions := regions) (fetch_of_slice hslice (k := 16) (hfl 16 (by decide)) hpcu8) hpcu8 (by decide)
  obtain ⟨u10, ru10, hpcu10, hmu10, hx21_10, hru10⟩ := step_add_ex (regions := regions) (fetch_of_slice hslice (k := 17) (hfl 17 (by decide)) hpcu9) hpcu9 (by decide)
  obtain ⟨u11, ru11, hpcu11, hmu11, hx21_11, hru11⟩ := step_add_ex (regions := regions) (fetch_of_slice hslice (k := 18) (hfl 18 (by decide)) hpcu10) hpcu10 (by decide)
  obtain ⟨u12, ru12, hpcu12, hmu12, hx22_12, hru12⟩ := step_lui_ex (regions := regions) (fetch_of_slice hslice (k := 19) (hfl 19 (by decide)) hpcu11) hpcu11 (by decide)
  obtain ⟨u13, ru13, hpcu13, hmu13, hx22_13, hru13⟩ := step_add_ex (regions := regions) (fetch_of_slice hslice (k := 20) (hfl 20 (by decide)) hpcu12) hpcu12 (by decide)
  obtain ⟨u14, ru14, hpcu14, hmu14, hx22_14, hru14⟩ := step_add_ex (regions := regions) (fetch_of_slice hslice (k := 21) (hfl 21 (by decide)) hpcu13) hpcu13 (by decide)
  have h5_u5 : u5.getReg .x5 = BitVec.ofNat 64 (112 * (i - 1)) := by
    have h5_3 : u3.getReg .x5 = BitVec.ofNat 64 (i - 1) := by
      rw [hx5_3, hru2 .x11 (by decide), hru1 .x11 (by decide), hr_s6 .x11 (by decide), hx11]; exact bv64_sub_one hi1 (by omega)
    rw [hx5_5, hru4 .x5 (by decide), h5_3, hx6_4, show signExtend12 (112 : BitVec 12) = BitVec.ofNat 64 112 by decide, bv64_mul, Nat.mul_comm]
  have h18_u1 : u1.getReg .x18 = BitVec.ofNat 64 sb := by rw [hx18_1, hr_s6 .x10 (by decide), hx10]
  have h22_14 : u14.getReg .x22 = BitVec.ofNat 64 (rRowAddr sb (i - 1)) := by
    rw [hx22_14, hx22_13, hru12 .x18 (by decide), hru11 .x18 (by decide), hru10 .x18 (by decide), hru9 .x18 (by decide),
        hru8 .x18 (by decide), hru7 .x18 (by decide), hru6 .x18 (by decide), hru5 .x18 (by decide), hru4 .x18 (by decide),
        hru3 .x18 (by decide), hru2 .x18 (by decide), h18_u1, hx22_12, lov_lui_055, bv64_add,
        hru13 .x5 (by decide), hru12 .x5 (by decide), hru11 .x5 (by decide), hru10 .x5 (by decide), hru9 .x5 (by decide),
        hru8 .x5 (by decide), hru7 .x5 (by decide), hru6 .x5 (by decide), h5_u5, bv64_add]
  obtain ⟨u15, ru15, hpcu15, hmu15, hx22_15, hru15⟩ :=
    step_addi_nat_ex (regions := regions) (off := 112) (fetch_of_slice hslice (k := 22) (hfl 22 (by decide)) hpcu14) hpcu14 (by decide) h22_14 (by decide)
  have hmu15_6 : u15.mem = s6.mem :=
    hmu15.trans (hmu14.trans (hmu13.trans (hmu12.trans (hmu11.trans (hmu10.trans (hmu9.trans (hmu8.trans
      (hmu7.trans (hmu6.trans (hmu5.trans (hmu4.trans (hmu3.trans (hmu2.trans hmu1)))))))))))))
  have hreg_u15_cs : ∀ r, IsCalleeSaved r → r ≠ .x1 → r ≠ .x18 → r ≠ .x19 → r ≠ .x20 → r ≠ .x21 → r ≠ .x22 →
      u15.getReg r = s0.getReg r := fun r hcs _ h18 h19 h20 h21 h22 => by
    have hnt := lov_cs_notTemp hcs
    exact (hru15 r h22).trans ((hru14 r h22).trans ((hru13 r h22).trans ((hru12 r h22).trans
      ((hru11 r h21).trans ((hru10 r h21).trans ((hru9 r h21).trans ((hru8 r h20).trans
        ((hru7 r h20).trans ((hru6 r h20).trans ((hru5 r hnt.1).trans ((hru4 r hnt.2.1).trans
          ((hru3 r hnt.1).trans ((hru2 r h19).trans ((hru1 r h18).trans (hr_s6 r hnt.1)))))))))))))))
  have hx18_15 : u15.getReg .x18 = BitVec.ofNat 64 sb := by
    rw [hru15 .x18 (by decide), hru14 .x18 (by decide), hru13 .x18 (by decide), hru12 .x18 (by decide),
        hru11 .x18 (by decide), hru10 .x18 (by decide), hru9 .x18 (by decide), hru8 .x18 (by decide),
        hru7 .x18 (by decide), hru6 .x18 (by decide), hru5 .x18 (by decide), hru4 .x18 (by decide),
        hru3 .x18 (by decide), hru2 .x18 (by decide), h18_u1]
  have hx19_15 : u15.getReg .x19 = BitVec.ofNat 64 (fpSlotAddr sb 0) := by
    rw [hru15 .x19 (by decide), hru14 .x19 (by decide), hru13 .x19 (by decide), hru12 .x19 (by decide),
        hru11 .x19 (by decide), hru10 .x19 (by decide), hru9 .x19 (by decide), hru8 .x19 (by decide),
        hru7 .x19 (by decide), hru6 .x19 (by decide), hru5 .x19 (by decide), hru4 .x19 (by decide),
        hru3 .x19 (by decide), hx19_2]; unfold fpSlotAddr OFF_FP_TB; congr 1; try omega
  have hx20_15 : u15.getReg .x20 = BitVec.ofNat 64 (muRowAddr sb (i - 1)) := by
    rw [hru15 .x20 (by decide), hru14 .x20 (by decide), hru13 .x20 (by decide), hru12 .x20 (by decide),
        hru11 .x20 (by decide), hru10 .x20 (by decide), hru9 .x20 (by decide), hx20_8, hx20_7,
        hru6 .x18 (by decide), hru5 .x18 (by decide), hru4 .x18 (by decide), hru3 .x18 (by decide),
        hru2 .x18 (by decide), h18_u1, hx20_6, lov_lui_057, bv64_add, hru7 .x5 (by decide),
        hru6 .x5 (by decide), h5_u5, bv64_add]
  have hx21_15 : u15.getReg .x21 = BitVec.ofNat 64 (dEntryAddr sb (i - 1)) := by
    rw [hru15 .x21 (by decide), hru14 .x21 (by decide), hru13 .x21 (by decide), hru12 .x21 (by decide),
        hx21_11, hx21_10, hru9 .x18 (by decide), hru8 .x18 (by decide), hru7 .x18 (by decide), hru6 .x18 (by decide),
        hru5 .x18 (by decide), hru4 .x18 (by decide), hru3 .x18 (by decide), hru2 .x18 (by decide),
        h18_u1, hx21_9, lov_lui_053, bv64_add, hru10 .x5 (by decide), hru9 .x5 (by decide), hru8 .x5 (by decide),
        hru7 .x5 (by decide), hru6 .x5 (by decide), h5_u5, bv64_add]
  have hx22_15' : u15.getReg .x22 = BitVec.ofNat 64 (rRowAddr sb i) := by
    rw [hx22_15]; unfold rRowAddr; congr 1; omega
  -- Step 1 (23..27): biMulS(slot 0, MU_row[i-1], MU_row[i-1], 14) -> mu_sq at slot 0 + 48
  obtain ⟨a1, ra1, hpca1, hma1, hx10_a1, hra1⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 23) (hfl 23 (by decide)) hpcu15) hpcu15 (by decide)
  obtain ⟨a2, ra2, hpca2, hma2, hx11_a2, hra2⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 24) (hfl 24 (by decide)) hpca1) hpca1 (by decide)
  obtain ⟨a3, ra3, hpca3, hma3, hx12_a3, hra3⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 25) (hfl 25 (by decide)) hpca2) hpca2 (by decide)
  obtain ⟨a4, ra4, hpca4, hma4, hx13_a4, hra4⟩ := step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 26) (hfl 26 (by decide)) hpca3) hpca3 (by decide)
  obtain ⟨ac, rjac, hpcac, hmac, hx1ac, hrac⟩ := step_jal_ex (regions := regions) (fetch_of_slice hslice (k := 27) (hfl 27 (by decide)) hpca4) hpca4 (pcAt_jl_small (by omega) hB.hbMulS) (by decide)
  have hmac_15 : ac.mem = u15.mem := hmac.trans (hma4.trans (hma3.trans (hma2.trans hma1)))
  have hreg_ac : ∀ r, IsCalleeSaved r → r ≠ .x1 → ac.getReg r = u15.getReg r := fun r hcs h1 => by
    have h10 : r ≠ .x10 := by rcases hcs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    have h11 : r ≠ .x11 := by rcases hcs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    have h12 : r ≠ .x12 := by rcases hcs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    have h13 : r ≠ .x13 := by rcases hcs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    exact (hrac r h1).trans ((hra4 r h13).trans ((hra3 r h12).trans ((hra2 r h11).trans (hra1 r h10))))
  obtain ⟨m1, rm1, hpcm1, hregm1, hmemm1, hvalm1⟩ :=
    biMulS_spec hB.hMulS (hsl_ok 0 2 (by decide)) (mem.muRow_ok (j := i - 1) (by omega)).toRead (mem.muRow_ok (j := i - 1) (by omega)).toRead
      (by left; unfold fpSlotAddr muRowAddr OFF_FP_TB OFF_MU_ROW; omega)
      (by left; unfold fpSlotAddr muRowAddr OFF_FP_TB OFF_MU_ROW; omega)
      (by decide) (by decide) (by omega) hpcac hx1ac
      (by rw [hrac .x10 (by decide), hra4 .x10 (by decide), hra3 .x10 (by decide), hra2 .x10 (by decide), hx10_a1, hx19_15])
      (by rw [hrac .x11 (by decide), hra4 .x11 (by decide), hra3 .x11 (by decide), hx11_a2, hra1 .x20 (by decide), hx20_15])
      (by rw [hrac .x12 (by decide), hra4 .x12 (by decide), hx12_a3, hra2 .x20 (by decide), hra1 .x20 (by decide), hx20_15])
      (by rw [hrac .x13 (by decide), hx13_a4]; decide)
  have hm_ac : getS ac (muRowAddr sb (i - 1)) 14 = getS s0 (muRowAddr sb (i - 1)) 14 := getS_congr fun w hw => by
    have : rdW ac (muRowAddr sb (i - 1) + 8 * w) = rdW s6 (muRowAddr sb (i - 1) + 8 * w) := by unfold rdW MachineState.getMem; rw [hmac_15, hmu15_6]
    rw [this]; exact hme_s6 _ (by unfold muRowAddr OFF_MU_ROW; omega) (by unfold muRowAddr OFF_MU_ROW OFF_DIVTMP; omega)
  rw [hm_ac] at hvalm1
  set M_val := getS s0 (muRowAddr sb (i - 1)) 14
  set D_val := getS s0 (dEntryAddr sb (i - 1)) 14
  set R_val := getS s0 (rRowAddr sb i) 14
  have hmusq_val : getS m1 (fpSlotAddr sb 0 + 48) 14 = (M_val * M_val) / (2 : Int) ^ 384 := by
    have hsh := getS_word_shift m1 (fpSlotAddr sb 0) 28 6 (by decide)
    rw [show 28 - 6 = 22 by decide, show 64 * 6 = 384 by decide, show 8 * 6 = 48 by decide, hvalm1] at hsh
    exact (getS_trunc_eq (by decide) (by decide) (fun _ _ => rfl) (hsh.symm ▸ hmu_sq_fit.1) (hsh.symm ▸ hmu_sq_fit.2)).trans hsh
  have hreg_m1 : ∀ r, IsCalleeSaved r → r ≠ .x1 → m1.getReg r = u15.getReg r := fun r hcs h1 =>
    (hregm1 r (lov_cs_mulPres hcs)).trans (hreg_ac r hcs h1)
  -- Step 2 (28..32): biMulS(slot 2, slot 0 + 48, D[i-1], 14) -> mu_sq_D at slot 2 + 48
  obtain ⟨b1, rb1, hpcb1, hmb1, hx10_b1, hrb1⟩ := step_addi_nat_ex (regions := regions) (off := 224) (fetch_of_slice hslice (k := 28) (hfl 28 (by decide)) hpcm1) hpcm1 (by decide) (by rw [hreg_m1 .x19 (by decide) (by decide), hx19_15]) (by decide)
  obtain ⟨b2, rb2, hpcb2, hmb2, hx11_b2, hrb2⟩ := step_addi_nat_ex (regions := regions) (off := 48) (fetch_of_slice hslice (k := 29) (hfl 29 (by decide)) hpcb1) hpcb1 (by decide) (by rw [hrb1 .x19 (by decide), hreg_m1 .x19 (by decide) (by decide), hx19_15]) (by decide)
  obtain ⟨b3, rb3, hpcb3, hmb3, hx12_b3, hrb3⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 30) (hfl 30 (by decide)) hpcb2) hpcb2 (by decide)
  obtain ⟨b4, rb4, hpcb4, hmb4, hx13_b4, hrb4⟩ := step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 31) (hfl 31 (by decide)) hpcb3) hpcb3 (by decide)
  obtain ⟨bc, rjbc, hpcbc, hmbc, hx1bc, hrbc⟩ := step_jal_ex (regions := regions) (fetch_of_slice hslice (k := 32) (hfl 32 (by decide)) hpcb4) hpcb4 (pcAt_jl_small (by omega) hB.hbMulS) (by decide)
  have hmbc_1 : bc.mem = m1.mem := hmbc.trans (hmb4.trans (hmb3.trans (hmb2.trans hmb1)))
  have hreg_bc : ∀ r, IsCalleeSaved r → r ≠ .x1 → bc.getReg r = u15.getReg r := fun r hcs h1 => by
    have h10 : r ≠ .x10 := by rcases hcs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    have h11 : r ≠ .x11 := by rcases hcs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    have h12 : r ≠ .x12 := by rcases hcs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    have h13 : r ≠ .x13 := by rcases hcs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    exact (hrbc r h1).trans ((hrb4 r h13).trans ((hrb3 r h12).trans ((hrb2 r h11).trans ((hrb1 r h10).trans (hreg_m1 r hcs h1)))))
  have hbuf_s0_48 : BufOk regions image (fpSlotAddr sb 0 + 48) 14 false := by
    have h := (hsl_ok 0 2 (by decide)).toRead.sub (off := 6) (n := 14) (by decide)
    simpa only [show 8 * 6 = 48 by decide] using h
  obtain ⟨m2, rm2, hpcm2, hregm2, hmemm2, hvalm2⟩ :=
    biMulS_spec hB.hMulS (hsl_ok 2 2 (by decide)) hbuf_s0_48 (mem.dEntry_ok (j := i - 1) (by omega)).toRead
      (by right; unfold fpSlotAddr; omega)
      (by left; unfold fpSlotAddr dEntryAddr OFF_FP_TB OFF_D; omega)
      (by decide) (by decide) (by omega) hpcbc hx1bc
      (by rw [hrbc .x10 (by decide), hrb4 .x10 (by decide), hrb3 .x10 (by decide), hrb2 .x10 (by decide), hx10_b1]; unfold fpSlotAddr; congr 1; try omega)
      (by rw [hrbc .x11 (by decide), hrb4 .x11 (by decide), hrb3 .x11 (by decide), hx11_b2])
      (by rw [hrbc .x12 (by decide), hrb4 .x12 (by decide), hx12_b3, hrb2 .x21 (by decide), hrb1 .x21 (by decide), hreg_m1 .x21 (by decide) (by decide), hx21_15])
      (by rw [hrbc .x13 (by decide), hx13_b4]; decide)
  have hD_bc : getS bc (dEntryAddr sb (i - 1)) 14 = D_val := getS_congr fun w hw => by
    have : rdW bc (dEntryAddr sb (i - 1) + 8 * w) = rdW m1 (dEntryAddr sb (i - 1) + 8 * w) := by unfold rdW MachineState.getMem; rw [hmbc_1]
    rw [this, hmemm1 _ (by unfold dEntryAddr OFF_D; omega) (by unfold fpSlotAddr dEntryAddr OFF_FP_TB OFF_D; omega)]
    have : rdW ac (dEntryAddr sb (i - 1) + 8 * w) = rdW s6 (dEntryAddr sb (i - 1) + 8 * w) := by unfold rdW MachineState.getMem; rw [hmac_15, hmu15_6]
    rw [this]; exact hme_s6 _ (by unfold dEntryAddr OFF_D; omega) (by unfold dEntryAddr OFF_D OFF_DIVTMP; omega)
  have hms_bc : getS bc (fpSlotAddr sb 0 + 48) 14 = (M_val * M_val) / (2 : Int) ^ 384 := by
    rw [← hmusq_val]; exact getS_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmbc_1]
  rw [hms_bc, hD_bc] at hvalm2
  have hmuD_val : getS m2 (fpSlotAddr sb 2 + 48) 14 = (((M_val * M_val) / (2 : Int) ^ 384) * D_val) / (2 : Int) ^ 384 := by
    have hsh := getS_word_shift m2 (fpSlotAddr sb 2) 28 6 (by decide)
    rw [show 28 - 6 = 22 by decide, show 64 * 6 = 384 by decide, show 8 * 6 = 48 by decide, hvalm2] at hsh
    exact (getS_trunc_eq (by decide) (by decide) (fun _ _ => rfl) (hsh.symm ▸ hmuD_fit.1) (hsh.symm ▸ hmuD_fit.2)).trans hsh
  have hreg_m2 : ∀ r, IsCalleeSaved r → r ≠ .x1 → m2.getReg r = u15.getReg r := fun r hcs h1 =>
    (hregm2 r (lov_cs_mulPres hcs)).trans (hreg_bc r hcs h1)
  -- Step 3 (33..37): biAdd(slot 4, R_row[i], slot 2 + 48, 14)
  obtain ⟨c1, rc1, hpcc1, hmc1, hx10_c1, hrc1⟩ := step_addi_nat_ex (regions := regions) (off := 448) (fetch_of_slice hslice (k := 33) (hfl 33 (by decide)) hpcm2) hpcm2 (by decide) (by rw [hreg_m2 .x19 (by decide) (by decide), hx19_15]) (by decide)
  obtain ⟨c2, rc2, hpcc2, hmc2, hx11_c2, hrc2⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 34) (hfl 34 (by decide)) hpcc1) hpcc1 (by decide)
  obtain ⟨c3, rc3, hpcc3, hmc3, hx12_c3, hrc3⟩ := step_addi_nat_ex (regions := regions) (off := 272) (fetch_of_slice hslice (k := 35) (hfl 35 (by decide)) hpcc2) hpcc2 (by decide) (by rw [hrc2 .x19 (by decide), hrc1 .x19 (by decide), hreg_m2 .x19 (by decide) (by decide), hx19_15]) (by decide)
  obtain ⟨c4, rc4, hpcc4, hmc4, hx13_c4, hrc4⟩ := step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 36) (hfl 36 (by decide)) hpcc3) hpcc3 (by decide)
  obtain ⟨cc, rjcc, hpccc, hmcc, hx1cc, hrcc⟩ := step_jal_ex (regions := regions) (fetch_of_slice hslice (k := 37) (hfl 37 (by decide)) hpcc4) hpcc4 (pcAt_jl_small (by omega) hB.hbAdd) (by decide)
  have hmcc_2 : cc.mem = m2.mem := hmcc.trans (hmc4.trans (hmc3.trans (hmc2.trans hmc1)))
  have hreg_cc : ∀ r, IsCalleeSaved r → r ≠ .x1 → cc.getReg r = u15.getReg r := fun r hcs h1 => by
    have h10 : r ≠ .x10 := by rcases hcs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    have h11 : r ≠ .x11 := by rcases hcs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    have h12 : r ≠ .x12 := by rcases hcs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    have h13 : r ≠ .x13 := by rcases hcs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    exact (hrcc r h1).trans ((hrc4 r h13).trans ((hrc3 r h12).trans ((hrc2 r h11).trans ((hrc1 r h10).trans (hreg_m2 r hcs h1)))))
  have hbuf_s2_48 : BufOk regions image (fpSlotAddr sb 2 + 48) 14 false := by
    have h := (hsl_ok 2 2 (by decide)).toRead.sub (off := 6) (n := 14) (by decide)
    simpa only [show 8 * 6 = 48 by decide] using h
  obtain ⟨m3, rm3, hpcm3, hregm3, hmemm3, _, hsum3⟩ :=
    biAdd_spec hB.hAdd (mem.fpSlot_ok (idx := 4) (by decide)) (mem.rRow_ok hi65).toRead hbuf_s2_48
      (by right; unfold fpSlotAddr rRowAddr OFF_FP_TB OFF_R_ROW; omega)
      (by right; unfold fpSlotAddr; omega)
      (by decide) (by omega) hpccc hx1cc
      (by rw [hrcc .x10 (by decide), hrc4 .x10 (by decide), hrc3 .x10 (by decide), hrc2 .x10 (by decide), hx10_c1]; unfold fpSlotAddr; congr 1; try omega)
      (by rw [hrcc .x11 (by decide), hrc4 .x11 (by decide), hrc3 .x11 (by decide), hx11_c2, hrc1 .x22 (by decide), hreg_m2 .x22 (by decide) (by decide), hx22_15'])
      (by rw [hrcc .x12 (by decide), hrc4 .x12 (by decide), hx12_c3]; unfold fpSlotAddr; congr 1; try omega)
      (by rw [hrcc .x13 (by decide), hx13_c4]; decide)
  have hR_cc : getS cc (rRowAddr sb i) 14 = R_val := getS_congr fun w hw => by
    have : rdW cc (rRowAddr sb i + 8 * w) = rdW m2 (rRowAddr sb i + 8 * w) := by unfold rdW MachineState.getMem; rw [hmcc_2]
    rw [this, hmemm2 _ (by unfold rRowAddr OFF_R_ROW; omega) (by unfold fpSlotAddr rRowAddr OFF_FP_TB OFF_R_ROW; omega)]
    have : rdW bc (rRowAddr sb i + 8 * w) = rdW m1 (rRowAddr sb i + 8 * w) := by unfold rdW MachineState.getMem; rw [hmbc_1]
    rw [this, hmemm1 _ (by unfold rRowAddr OFF_R_ROW; omega) (by unfold fpSlotAddr rRowAddr OFF_FP_TB OFF_R_ROW; omega)]
    have : rdW ac (rRowAddr sb i + 8 * w) = rdW s6 (rRowAddr sb i + 8 * w) := by unfold rdW MachineState.getMem; rw [hmac_15, hmu15_6]
    rw [this]; exact hme_s6 _ (by unfold rRowAddr OFF_R_ROW; omega) (by unfold rRowAddr OFF_R_ROW OFF_DIVTMP; omega)
  have hmuD_cc : getS cc (fpSlotAddr sb 2 + 48) 14 = (((M_val * M_val) / (2 : Int) ^ 384) * D_val) / (2 : Int) ^ 384 := by
    rw [← hmuD_val]; exact getS_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmcc_2]
  have hsum_val : getS m3 (fpSlotAddr sb 4) 14 = R_val + (((M_val * M_val) / (2 : Int) ^ 384) * D_val) / (2 : Int) ^ 384 := by
    have h := getS_add_of_biAdd (by decide) hsum3 (by rw [hR_cc, hmuD_cc]; exact hsum_fit.1) (by rw [hR_cc, hmuD_cc]; exact hsum_fit.2.1)
    rw [h, hR_cc, hmuD_cc]
  have hreg_m3 : ∀ r, IsCalleeSaved r → r ≠ .x1 → m3.getReg r = u15.getReg r := fun r hcs h1 =>
    (hregm3 r hcs).trans (hreg_cc r hcs h1)
  -- Step 4 (38..47): slot 5 = 100, slot 6..7 = 100 * sum
  obtain ⟨z1, rz1, hpcz1, hmz1, hx10_z1, hrz1⟩ := step_addi_nat_ex (regions := regions) (off := 560) (fetch_of_slice hslice (k := 38) (hfl 38 (by decide)) hpcm3) hpcm3 (by decide) (by rw [hreg_m3 .x19 (by decide) (by decide), hx19_15]) (by decide)
  obtain ⟨z2, rz2, hpcz2, hmz2, hx11_z2, hrz2⟩ := step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 39) (hfl 39 (by decide)) hpcz1) hpcz1 (by decide)
  obtain ⟨zc, rjzc, hpczc, hmzc, hx1zc, hrzc⟩ := step_jal_ex (regions := regions) (fetch_of_slice hslice (k := 40) (hfl 40 (by decide)) hpcz2) hpcz2 (pcAt_jl_small (by omega) hB.hbZero) (by decide)
  have hmzc_3 : zc.mem = m3.mem := hmzc.trans (hmz2.trans hmz1)
  have hreg_zc : ∀ r, IsCalleeSaved r → r ≠ .x1 → zc.getReg r = u15.getReg r := fun r hcs h1 => by
    have h10 : r ≠ .x10 := by rcases hcs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    have h11 : r ≠ .x11 := by rcases hcs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    exact (hrzc r h1).trans ((hrz2 r h11).trans ((hrz1 r h10).trans (hreg_m3 r hcs h1)))
  obtain ⟨m4, rm4, hpcm4, hregm4, hmemm4, hz4⟩ :=
    biZero_spec hB.hZero (mem.fpSlot_ok (idx := 5) (by decide)) (by decide) (by omega) hpczc hx1zc
      (by rw [hrzc .x10 (by decide), hrz2 .x10 (by decide), hx10_z1]; unfold fpSlotAddr; congr 1; try omega)
      (by rw [hrzc .x11 (by decide), hx11_z2]; decide)
  have hreg_m4 : ∀ r, IsCalleeSaved r → r ≠ .x1 → m4.getReg r = u15.getReg r := fun r hcs h1 =>
    (hregm4 r (lov_cs_notTemp hcs)).trans (hreg_zc r hcs h1)
  obtain ⟨d1, rd1, hpcd1, hmd1, hx5_d1, hrd1⟩ := step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 41) (hfl 41 (by decide)) hpcm4) hpcm4 (by decide)
  have hs5_addr : d1.getReg .x19 + signExtend12 (560 : BitVec 12) = BitVec.ofNat 64 (fpSlotAddr sb 5 + 8 * 0) := by
    rw [hrd1 .x19 (by decide), hreg_m4 .x19 (by decide) (by decide), hx19_15,
        show signExtend12 (560 : BitVec 12) = BitVec.ofNat 64 560 by decide, bv64_add]; unfold fpSlotAddr; congr 1; try omega
  obtain ⟨d2, rd2, hpcd2, hwd2, hfd2, hrd2⟩ := step_sd_buf_ex (regions := regions) (i := 0) (fetch_of_slice hslice (k := 42) (hfl 42 (by decide)) hpcd1) hpcd1 (mem.fpSlot_ok (idx := 5) (by decide)) (by decide) hs5_addr
  obtain ⟨d3, rd3, hpcd3, hmd3, hx10_d3, hrd3⟩ := step_addi_nat_ex (regions := regions) (off := 672) (fetch_of_slice hslice (k := 43) (hfl 43 (by decide)) hpcd2) hpcd2 (by decide) (by rw [hrd2 .x19, hrd1 .x19 (by decide), hreg_m4 .x19 (by decide) (by decide), hx19_15]) (by decide)
  obtain ⟨d4, rd4, hpcd4, hmd4, hx11_d4, hrd4⟩ := step_addi_nat_ex (regions := regions) (off := 560) (fetch_of_slice hslice (k := 44) (hfl 44 (by decide)) hpcd3) hpcd3 (by decide) (by rw [hrd3 .x19 (by decide), hrd2 .x19, hrd1 .x19 (by decide), hreg_m4 .x19 (by decide) (by decide), hx19_15]) (by decide)
  obtain ⟨d5, rd5, hpcd5, hmd5, hx12_d5, hrd5⟩ := step_addi_nat_ex (regions := regions) (off := 448) (fetch_of_slice hslice (k := 45) (hfl 45 (by decide)) hpcd4) hpcd4 (by decide) (by rw [hrd4 .x19 (by decide), hrd3 .x19 (by decide), hrd2 .x19, hrd1 .x19 (by decide), hreg_m4 .x19 (by decide) (by decide), hx19_15]) (by decide)
  obtain ⟨d6, rd6, hpcd6, hmd6, hx13_d6, hrd6⟩ := step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 46) (hfl 46 (by decide)) hpcd5) hpcd5 (by decide)
  obtain ⟨dc, rjdc, hpcdc, hmdc, hx1dc, hrdc⟩ := step_jal_ex (regions := regions) (fetch_of_slice hslice (k := 47) (hfl 47 (by decide)) hpcd6) hpcd6 (pcAt_jl_small (by omega) hB.hbMulS) (by decide)
  have hmdc_d2 : dc.mem = d2.mem := hmdc.trans (hmd6.trans (hmd5.trans (hmd4.trans hmd3)))
  have hreg_dc : ∀ r, IsCalleeSaved r → r ≠ .x1 → dc.getReg r = u15.getReg r := fun r hcs h1 => by
    have hnt := lov_cs_notTemp hcs
    have h10 : r ≠ .x10 := by rcases hcs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    have h11 : r ≠ .x11 := by rcases hcs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    have h12 : r ≠ .x12 := by rcases hcs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    have h13 : r ≠ .x13 := by rcases hcs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    exact (hrdc r h1).trans ((hrd6 r h13).trans ((hrd5 r h12).trans ((hrd4 r h11).trans ((hrd3 r h10).trans
      ((hrd2 r).trans ((hrd1 r hnt.1).trans (hreg_m4 r hcs h1)))))))
  obtain ⟨m5, rm5, hpcm5, hregm5, hmemm5, hvalm5⟩ :=
    biMulS_spec hB.hMulS (hsl_ok 6 2 (by decide)) (mem.fpSlot_ok (idx := 5) (by decide)).toRead (mem.fpSlot_ok (idx := 4) (by decide)).toRead
      (by right; unfold fpSlotAddr; omega) (by right; unfold fpSlotAddr; omega)
      (by decide) (by decide) (by omega) hpcdc hx1dc
      (by rw [hrdc .x10 (by decide), hrd6 .x10 (by decide), hrd5 .x10 (by decide), hrd4 .x10 (by decide), hx10_d3]; unfold fpSlotAddr; congr 1; try omega)
      (by rw [hrdc .x11 (by decide), hrd6 .x11 (by decide), hrd5 .x11 (by decide), hx11_d4]; unfold fpSlotAddr; congr 1; try omega)
      (by rw [hrdc .x12 (by decide), hrd6 .x12 (by decide), hx12_d5]; unfold fpSlotAddr; congr 1; try omega)
      (by rw [hrdc .x13 (by decide), hx13_d6]; decide)
  have h100_dc : getS dc (fpSlotAddr sb 5) 14 = 100 := getS_small_const (by decide)
    (by have : rdW dc (fpSlotAddr sb 5 + 8 * 0) = rdW d2 (fpSlotAddr sb 5 + 8 * 0) := by unfold rdW MachineState.getMem; rw [hmdc_d2]
        rw [this, hwd2, hx5_d1]; decide)
    (fun j hj1 hj14 => by
      have : rdW dc (fpSlotAddr sb 5 + 8 * j) = rdW d2 (fpSlotAddr sb 5 + 8 * j) := by unfold rdW MachineState.getMem; rw [hmdc_d2]
      rw [this, hfd2 _ (by unfold fpSlotAddr OFF_FP_TB; omega) (by omega)]
      have : rdW d1 (fpSlotAddr sb 5 + 8 * j) = rdW m4 (fpSlotAddr sb 5 + 8 * j) := by unfold rdW MachineState.getMem; rw [hmd1]
      rw [this, (getU_eq_zero_iff m4 (fpSlotAddr sb 5) 14).mp hz4 j hj14])
  have hsum_dc : getS dc (fpSlotAddr sb 4) 14 = R_val + (((M_val * M_val) / (2 : Int) ^ 384) * D_val) / (2 : Int) ^ 384 := by
    rw [← hsum_val]; apply getS_congr; intro w hw
    have : rdW dc (fpSlotAddr sb 4 + 8 * w) = rdW d2 (fpSlotAddr sb 4 + 8 * w) := by unfold rdW MachineState.getMem; rw [hmdc_d2]
    rw [this, hfd2 _ (by unfold fpSlotAddr OFF_FP_TB; omega) (by unfold fpSlotAddr; omega)]
    have : rdW d1 (fpSlotAddr sb 4 + 8 * w) = rdW m4 (fpSlotAddr sb 4 + 8 * w) := by unfold rdW MachineState.getMem; rw [hmd1]
    rw [this, hmemm4 _ (by unfold fpSlotAddr OFF_FP_TB; omega) (by unfold fpSlotAddr; omega)]
    unfold rdW MachineState.getMem; rw [hmzc_3]
  rw [h100_dc, hsum_dc] at hvalm5
  have hlhs_val : getS m5 (fpSlotAddr sb 6) 14 = 100 * (R_val + (((M_val * M_val) / (2 : Int) ^ 384) * D_val) / (2 : Int) ^ 384) :=
    (getS_trunc_eq (by decide) (by decide) (fun _ _ => rfl) (hvalm5.symm ▸ hsum_fit.2.2.1) (hvalm5.symm ▸ hsum_fit.2.2.2.1)).trans hvalm5
  have hreg_m5 : ∀ r, IsCalleeSaved r → r ≠ .x1 → m5.getReg r = u15.getReg r := fun r hcs h1 =>
    (hregm5 r (lov_cs_mulPres hcs)).trans (hreg_dc r hcs h1)
  -- Step 5 (48..54): slot 5 = 99, slot 8..9 = 99 * D[i-1]
  obtain ⟨f1, rf1, hpcf1, hmf1, hx5_f1, hrf1⟩ := step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 48) (hfl 48 (by decide)) hpcm5) hpcm5 (by decide)
  have hs5_f1 : f1.getReg .x19 + signExtend12 (560 : BitVec 12) = BitVec.ofNat 64 (fpSlotAddr sb 5 + 8 * 0) := by
    rw [hrf1 .x19 (by decide), hreg_m5 .x19 (by decide) (by decide), hx19_15,
        show signExtend12 (560 : BitVec 12) = BitVec.ofNat 64 560 by decide, bv64_add]; unfold fpSlotAddr; congr 1; try omega
  obtain ⟨f2, rf2, hpcf2, hwf2, hff2, hrf2⟩ := step_sd_buf_ex (regions := regions) (i := 0) (fetch_of_slice hslice (k := 49) (hfl 49 (by decide)) hpcf1) hpcf1 (mem.fpSlot_ok (idx := 5) (by decide)) (by decide) hs5_f1
  obtain ⟨f3, rf3, hpcf3, hmf3, hx10_f3, hrf3⟩ := step_addi_nat_ex (regions := regions) (off := 896) (fetch_of_slice hslice (k := 50) (hfl 50 (by decide)) hpcf2) hpcf2 (by decide) (by rw [hrf2 .x19, hrf1 .x19 (by decide), hreg_m5 .x19 (by decide) (by decide), hx19_15]) (by decide)
  obtain ⟨f4, rf4, hpcf4, hmf4, hx11_f4, hrf4⟩ := step_addi_nat_ex (regions := regions) (off := 560) (fetch_of_slice hslice (k := 51) (hfl 51 (by decide)) hpcf3) hpcf3 (by decide) (by rw [hrf3 .x19 (by decide), hrf2 .x19, hrf1 .x19 (by decide), hreg_m5 .x19 (by decide) (by decide), hx19_15]) (by decide)
  obtain ⟨f5, rf5, hpcf5, hmf5, hx12_f5, hrf5⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 52) (hfl 52 (by decide)) hpcf4) hpcf4 (by decide)
  obtain ⟨f6, rf6, hpcf6, hmf6, hx13_f6, hrf6⟩ := step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 53) (hfl 53 (by decide)) hpcf5) hpcf5 (by decide)
  obtain ⟨fc, rjfc, hpcfc, hmfc, hx1fc, hrfc⟩ := step_jal_ex (regions := regions) (fetch_of_slice hslice (k := 54) (hfl 54 (by decide)) hpcf6) hpcf6 (pcAt_jl_small (by omega) hB.hbMulS) (by decide)
  have hmfc_f2 : fc.mem = f2.mem := hmfc.trans (hmf6.trans (hmf5.trans (hmf4.trans hmf3)))
  have hreg_fc : ∀ r, IsCalleeSaved r → r ≠ .x1 → fc.getReg r = u15.getReg r := fun r hcs h1 => by
    have hnt := lov_cs_notTemp hcs
    have h10 : r ≠ .x10 := by rcases hcs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    have h11 : r ≠ .x11 := by rcases hcs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    have h12 : r ≠ .x12 := by rcases hcs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    have h13 : r ≠ .x13 := by rcases hcs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    exact (hrfc r h1).trans ((hrf6 r h13).trans ((hrf5 r h12).trans ((hrf4 r h11).trans ((hrf3 r h10).trans
      ((hrf2 r).trans ((hrf1 r hnt.1).trans (hreg_m5 r hcs h1)))))))
  obtain ⟨m6, rm6, hpcm6, hregm6, hmemm6, hvalm6⟩ :=
    biMulS_spec hB.hMulS (hsl_ok 8 2 (by decide)) (mem.fpSlot_ok (idx := 5) (by decide)).toRead (mem.dEntry_ok (j := i - 1) (by omega)).toRead
      (by right; unfold fpSlotAddr; omega) (by left; unfold fpSlotAddr dEntryAddr OFF_FP_TB OFF_D; omega)
      (by decide) (by decide) (by omega) hpcfc hx1fc
      (by rw [hrfc .x10 (by decide), hrf6 .x10 (by decide), hrf5 .x10 (by decide), hrf4 .x10 (by decide), hx10_f3]; unfold fpSlotAddr; congr 1; try omega)
      (by rw [hrfc .x11 (by decide), hrf6 .x11 (by decide), hrf5 .x11 (by decide), hx11_f4]; unfold fpSlotAddr; congr 1; try omega)
      (by rw [hrfc .x12 (by decide), hrf6 .x12 (by decide), hx12_f5, hrf4 .x21 (by decide), hrf3 .x21 (by decide), hrf2 .x21, hrf1 .x21 (by decide), hreg_m5 .x21 (by decide) (by decide), hx21_15])
      (by rw [hrfc .x13 (by decide), hx13_f6]; decide)
  have hme_m5_m4 : ∀ a, a < 2 ^ 64 → (a < fpSlotAddr sb 5 ∨ fpSlotAddr sb 10 ≤ a) → rdW fc a = rdW m4 a := fun a ha hd => by
    have : rdW fc a = rdW f2 a := by unfold rdW MachineState.getMem; rw [hmfc_f2]
    rw [this, hff2 a ha (by unfold fpSlotAddr at *; omega)]
    have : rdW f1 a = rdW m5 a := by unfold rdW MachineState.getMem; rw [hmf1]
    rw [this, hmemm5 a ha (by unfold fpSlotAddr at *; omega)]
    have : rdW dc a = rdW d2 a := by unfold rdW MachineState.getMem; rw [hmdc_d2]
    rw [this, hfd2 a ha (by unfold fpSlotAddr at *; omega)]; unfold rdW MachineState.getMem; rw [hmd1]
  have h99_fc : getS fc (fpSlotAddr sb 5) 14 = 99 := getS_small_const (by decide)
    (by have : rdW fc (fpSlotAddr sb 5 + 8 * 0) = rdW f2 (fpSlotAddr sb 5 + 8 * 0) := by unfold rdW MachineState.getMem; rw [hmfc_f2]
        rw [this, hwf2, hx5_f1]; decide)
    (fun j hj1 hj14 => by
      have : rdW fc (fpSlotAddr sb 5 + 8 * j) = rdW f2 (fpSlotAddr sb 5 + 8 * j) := by unfold rdW MachineState.getMem; rw [hmfc_f2]
      rw [this, hff2 _ (by unfold fpSlotAddr OFF_FP_TB; omega) (by omega)]
      have : rdW f1 (fpSlotAddr sb 5 + 8 * j) = rdW m5 (fpSlotAddr sb 5 + 8 * j) := by unfold rdW MachineState.getMem; rw [hmf1]
      rw [this, hmemm5 _ (by unfold fpSlotAddr OFF_FP_TB; omega) (by unfold fpSlotAddr; omega)]
      have : rdW dc (fpSlotAddr sb 5 + 8 * j) = rdW d2 (fpSlotAddr sb 5 + 8 * j) := by unfold rdW MachineState.getMem; rw [hmdc_d2]
      rw [this, hfd2 _ (by unfold fpSlotAddr OFF_FP_TB; omega) (by omega)]
      have : rdW d1 (fpSlotAddr sb 5 + 8 * j) = rdW m4 (fpSlotAddr sb 5 + 8 * j) := by unfold rdW MachineState.getMem; rw [hmd1]
      rw [this, (getU_eq_zero_iff m4 (fpSlotAddr sb 5) 14).mp hz4 j hj14])
  have hme_all_not_slots : ∀ a, a < 2 ^ 64 → (a < fpSlotAddr sb 0 ∨ fpSlotAddr sb 10 ≤ a) → rdW m6 a = rdW s6 a := fun a ha hd => by
    rw [hmemm6 a ha (by unfold fpSlotAddr at *; omega), hme_m5_m4 a ha (by unfold fpSlotAddr at *; omega),
        hmemm4 a ha (by unfold fpSlotAddr at *; omega)]
    have : rdW zc a = rdW m3 a := by unfold rdW MachineState.getMem; rw [hmzc_3]
    rw [this, hmemm3 a ha (by unfold fpSlotAddr at *; omega)]
    have : rdW cc a = rdW m2 a := by unfold rdW MachineState.getMem; rw [hmcc_2]
    rw [this, hmemm2 a ha (by unfold fpSlotAddr at *; omega)]
    have : rdW bc a = rdW m1 a := by unfold rdW MachineState.getMem; rw [hmbc_1]
    rw [this, hmemm1 a ha (by unfold fpSlotAddr at *; omega)]
    unfold rdW MachineState.getMem; rw [hmac_15, hmu15_6]
  have hD_fc : getS fc (dEntryAddr sb (i - 1)) 14 = D_val := getS_congr fun w hw => by
    have : rdW fc (dEntryAddr sb (i - 1) + 8 * w) = rdW m6 (dEntryAddr sb (i - 1) + 8 * w) :=
      (hmemm6 _ (by unfold dEntryAddr OFF_D; omega) (by unfold fpSlotAddr dEntryAddr OFF_FP_TB OFF_D; omega)).symm
    rw [this, hme_all_not_slots _ (by unfold dEntryAddr OFF_D; omega) (by unfold fpSlotAddr dEntryAddr OFF_FP_TB OFF_D; omega)]
    exact hme_s6 _ (by unfold dEntryAddr OFF_D; omega) (by unfold dEntryAddr OFF_D OFF_DIVTMP; omega)
  rw [h99_fc, hD_fc] at hvalm6
  have hrhs_val : getS m6 (fpSlotAddr sb 8) 14 = 99 * D_val :=
    (getS_trunc_eq (by decide) (by decide) (fun _ _ => rfl) (hvalm6.symm ▸ hsum_fit.2.2.2.2.1) (hvalm6.symm ▸ hsum_fit.2.2.2.2.2)).trans hvalm6
  have hlhs_m6 : getS m6 (fpSlotAddr sb 6) 14 = 100 * (R_val + (((M_val * M_val) / (2 : Int) ^ 384) * D_val) / (2 : Int) ^ 384) := by
    rw [← hlhs_val]; apply getS_congr; intro w hw
    rw [hmemm6 _ (by unfold fpSlotAddr OFF_FP_TB; omega) (by unfold fpSlotAddr; omega)]
    have : rdW fc (fpSlotAddr sb 6 + 8 * w) = rdW f2 (fpSlotAddr sb 6 + 8 * w) := by unfold rdW MachineState.getMem; rw [hmfc_f2]
    rw [this, hff2 _ (by unfold fpSlotAddr OFF_FP_TB; omega) (by unfold fpSlotAddr; omega)]
    unfold rdW MachineState.getMem; rw [hmf1]
  have hreg_m6 : ∀ r, IsCalleeSaved r → r ≠ .x1 → m6.getReg r = u15.getReg r := fun r hcs h1 =>
    (hregm6 r (lov_cs_mulPres hcs)).trans (hreg_fc r hcs h1)
  -- Step 6 (55..59): biCmpS(slot 6, slot 8, 14) + SLT x10, x10, x0
  obtain ⟨g1, rg1, hpcg1, hmg1, hx10_g1, hrg1⟩ := step_addi_nat_ex (regions := regions) (off := 672) (fetch_of_slice hslice (k := 55) (hfl 55 (by decide)) hpcm6) hpcm6 (by decide) (by rw [hreg_m6 .x19 (by decide) (by decide), hx19_15]) (by decide)
  obtain ⟨g2, rg2, hpcg2, hmg2, hx11_g2, hrg2⟩ := step_addi_nat_ex (regions := regions) (off := 896) (fetch_of_slice hslice (k := 56) (hfl 56 (by decide)) hpcg1) hpcg1 (by decide) (by rw [hrg1 .x19 (by decide), hreg_m6 .x19 (by decide) (by decide), hx19_15]) (by decide)
  obtain ⟨g3, rg3, hpcg3, hmg3, hx12_g3, hrg3⟩ := step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 57) (hfl 57 (by decide)) hpcg2) hpcg2 (by decide)
  obtain ⟨gc, rjgc, hpcgc, hmgc, hx1gc, hrgc⟩ := step_jal_ex (regions := regions) (fetch_of_slice hslice (k := 58) (hfl 58 (by decide)) hpcg3) hpcg3 (pcAt_jl_small (by omega) hB.hbCmpS) (by decide)
  have hmgc_6 : gc.mem = m6.mem := hmgc.trans (hmg3.trans (hmg2.trans hmg1))
  have hreg_gc : ∀ r, IsCalleeSaved r → r ≠ .x1 → gc.getReg r = u15.getReg r := fun r hcs h1 => by
    have h10 : r ≠ .x10 := by rcases hcs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    have h11 : r ≠ .x11 := by rcases hcs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    have h12 : r ≠ .x12 := by rcases hcs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    exact (hrgc r h1).trans ((hrg3 r h12).trans ((hrg2 r h11).trans ((hrg1 r h10).trans (hreg_m6 r hcs h1))))
  obtain ⟨m7, rcmp, hpcm7, hmm7, hregm7, hcmp7⟩ :=
    biCmpS_spec hB.hCmpS (mem.fpSlot_ok (idx := 6) (by decide)).toRead (mem.fpSlot_ok (idx := 8) (by decide)).toRead
      (by decide) (by decide) (by omega) hpcgc hx1gc
      (by rw [hrgc .x10 (by decide), hrg3 .x10 (by decide), hrg2 .x10 (by decide), hx10_g1]; unfold fpSlotAddr; congr 1; try omega)
      (by rw [hrgc .x11 (by decide), hrg3 .x11 (by decide), hx11_g2]; unfold fpSlotAddr; congr 1; try omega)
      (by rw [hrgc .x12 (by decide), hx12_g3]; decide)
  obtain ⟨e0, rslt, hpce0, hme0, hx10_e0, hre0⟩ :=
    step_slt_ex (regions := regions) (fetch_of_slice hslice (k := 59) (hfl 59 (by decide)) hpcm7) hpcm7 (by decide)
  have hme0_m6 : e0.mem = m6.mem := hme0.trans (hmm7.trans hmgc_6)
  have hx10_val : e0.getReg .x10 =
      if 100 * (R_val + (((M_val * M_val) / (2 : Int) ^ 384) * D_val) / (2 : Int) ^ 384) < 99 * D_val
      then 1#64 else 0#64 := by
    have h6 : getS gc (fpSlotAddr sb 6) 14 = getS m6 (fpSlotAddr sb 6) 14 := getS_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmgc_6]
    have h8 : getS gc (fpSlotAddr sb 8) 14 = getS m6 (fpSlotAddr sb 8) 14 := getS_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmgc_6]
    rw [hx10_e0, hcmp7, h6, h8, hlhs_m6, hrhs_val, getReg_x0]; exact slt_cmpValS_zero _ _
  -- Epilogue 60..68
  obtain ⟨e1, re1, hpce1, hme1, hx5_e1, hre1⟩ := step_lui_ex (regions := regions) (fetch_of_slice hslice (k := 60) (hfl 60 (by decide)) hpce0) hpce0 (by decide)
  obtain ⟨e2, re2, hpce2, hme2, hx5_e2, hre2⟩ := step_add_ex (regions := regions) (fetch_of_slice hslice (k := 61) (hfl 61 (by decide)) hpce1) hpce1 (by decide)
  have h5_e2 : e2.getReg .x5 = BitVec.ofNat 64 (sb + OFF_DIVTMP) := by
    rw [hx5_e2, hre1 .x18 (by decide), hre0 .x18 (by decide), hregm7 .x18 (by decide), hreg_gc .x18 (by decide) (by decide), hx18_15, hx5_e1, lov_lui_0B0, bv64_add]
  obtain ⟨e3, re3, hpce3, hme3, hx1_e3, hre3⟩ := step_ld_buf_ex (regions := regions) (i := 0) (fetch_of_slice hslice (k := 62) (hfl 62 (by decide)) hpce2) hpce2 hdt_buf.toRead (by decide) (by rw [h5_e2]; exact ha_dt 0 (by decide) (by decide)) (by decide)
  obtain ⟨e4, re4, hpce4, hme4, hx22_e4, hre4⟩ := step_ld_buf_ex (regions := regions) (i := 5) (fetch_of_slice hslice (k := 63) (hfl 63 (by decide)) hpce3) hpce3 hdt_buf.toRead (by decide) (by rw [hre3 .x5 (by decide), h5_e2]; exact ha_dt 40 (by decide) (by decide)) (by decide)
  obtain ⟨e5, re5, hpce5, hme5, hx21_e5, hre5⟩ := step_ld_buf_ex (regions := regions) (i := 4) (fetch_of_slice hslice (k := 64) (hfl 64 (by decide)) hpce4) hpce4 hdt_buf.toRead (by decide) (by rw [hre4 .x5 (by decide), hre3 .x5 (by decide), h5_e2]; exact ha_dt 32 (by decide) (by decide)) (by decide)
  obtain ⟨e6, re6, hpce6, hme6, hx20_e6, hre6⟩ := step_ld_buf_ex (regions := regions) (i := 3) (fetch_of_slice hslice (k := 65) (hfl 65 (by decide)) hpce5) hpce5 hdt_buf.toRead (by decide) (by rw [hre5 .x5 (by decide), hre4 .x5 (by decide), hre3 .x5 (by decide), h5_e2]; exact ha_dt 24 (by decide) (by decide)) (by decide)
  obtain ⟨e7, re7, hpce7, hme7, hx19_e7, hre7⟩ := step_ld_buf_ex (regions := regions) (i := 2) (fetch_of_slice hslice (k := 66) (hfl 66 (by decide)) hpce6) hpce6 hdt_buf.toRead (by decide) (by rw [hre6 .x5 (by decide), hre5 .x5 (by decide), hre4 .x5 (by decide), hre3 .x5 (by decide), h5_e2]; exact ha_dt 16 (by decide) (by decide)) (by decide)
  obtain ⟨e8, re8, hpce8, hme8, hx18_e8, hre8⟩ := step_ld_buf_ex (regions := regions) (i := 1) (fetch_of_slice hslice (k := 67) (hfl 67 (by decide)) hpce7) hpce7 hdt_buf.toRead (by decide) (by rw [hre7 .x5 (by decide), hre6 .x5 (by decide), hre5 .x5 (by decide), hre4 .x5 (by decide), hre3 .x5 (by decide), h5_e2]; exact ha_dt 8 (by decide) (by decide)) (by decide)
  have hdt_pres : ∀ off < 48, rdW m6 (sb + OFF_DIVTMP + off) = rdW s6 (sb + OFF_DIVTMP + off) := fun off hoff =>
    hme_all_not_slots _ (by unfold OFF_DIVTMP; omega) (by unfold fpSlotAddr OFF_FP_TB OFF_DIVTMP; omega)
  have hx1_e8 : e8.getReg .x1 = pcAt ret := by
    rw [hre8 .x1 (by decide), hre7 .x1 (by decide), hre6 .x1 (by decide), hre5 .x1 (by decide), hre4 .x1 (by decide), hx1_e3]
    have : rdW e2 (sb + OFF_DIVTMP + 8 * 0) = rdW m6 (sb + OFF_DIVTMP + 0) := by unfold rdW MachineState.getMem; rw [hme2, hme1, hme0_m6, Nat.mul_zero]
    rw [this, hdt_pres 0 (by decide), hsave_s6.1, hra]
  obtain ⟨sf, rf, hpcf, hmf, hrf⟩ :=
    step_ret_ex (regions := regions) (fetch_of_slice hslice (k := 68) (hfl 68 (by decide)) hpce8) hpce8 hx1_e8 hret
  have hmf_m6 : sf.mem = m6.mem := hmf.trans (hme8.trans (hme7.trans (hme6.trans (hme5.trans (hme4.trans (hme3.trans (hme2.trans (hme1.trans hme0_m6))))))))
  have rd_m6 : ∀ st : State, st.mem = m6.mem → ∀ a, rdW st a = rdW m6 a := fun _ hm a => by unfold rdW MachineState.getMem; rw [hm]
  have rpro := (((((((rp0.thenDo rp1).thenDo r1).thenDo r2).thenDo r3).thenDo r4).thenDo r5).thenDo r6)
  have rset1 := (((((((ru1.thenDo ru2).thenDo ru3).thenDo ru4).thenDo ru5).thenDo ru6).thenDo ru7).thenDo ru8)
  have rset2 := (((((ru9.thenDo ru10).thenDo ru11).thenDo ru12).thenDo ru13).thenDo ru14).thenDo ru15
  have rA := (((ra1.thenDo ra2).thenDo ra3).thenDo ra4).thenDo rjac
  have rB := (((rb1.thenDo rb2).thenDo rb3).thenDo rb4).thenDo rjbc
  have rC := (((rc1.thenDo rc2).thenDo rc3).thenDo rc4).thenDo rjcc
  have rZ := (rz1.thenDo rz2).thenDo rjzc
  have rD := (((((rd1.thenDo rd2).thenDo rd3).thenDo rd4).thenDo rd5).thenDo rd6).thenDo rjdc
  have rF := (((((rf1.thenDo rf2).thenDo rf3).thenDo rf4).thenDo rf5).thenDo rf6).thenDo rjfc
  have rG := ((rg1.thenDo rg2).thenDo rg3).thenDo rjgc
  have rE := ((((((((rslt.thenDo re1).thenDo re2).thenDo re3).thenDo re4).thenDo re5).thenDo re6).thenDo re7).thenDo re8).thenDo rf
  have rtot :=
    ((((((((((((((GuardedRunsLe.of_exact ((rpro.thenDo rset1).thenDo rset2)).thenDo (GuardedRunsLe.of_exact rA)).thenDo rm1).thenDo
      (GuardedRunsLe.of_exact rB)).thenDo rm2).thenDo (GuardedRunsLe.of_exact rC)).thenDo rm3).thenDo
      (GuardedRunsLe.of_exact rZ)).thenDo rm4).thenDo (GuardedRunsLe.of_exact rD)).thenDo rm5).thenDo
      (GuardedRunsLe.of_exact rF)).thenDo rm6).thenDo (GuardedRunsLe.of_exact rG)).thenDo rcmp |>.thenDo (GuardedRunsLe.of_exact rE)
  refine ⟨sf, rtot.mono (by omega) (by omega), hpcf,
    fun a ha hnot => by
      rw [rd_m6 sf hmf_m6 a, hme_all_not_slots a ha (by unfold LovTestMod at hnot; omega)]
      exact hme_s6 a ha (by unfold LovTestMod at hnot; omega),
    fun r hcs => by
      by_cases h1 : r = .x1
      · subst h1; rw [hrf .x1, hx1_e8, hra]
      · by_cases h18 : r = .x18
        · subst h18; rw [hrf .x18, hx18_e8, rd_m6 e7 (hme7.trans (hme6.trans (hme5.trans (hme4.trans (hme3.trans (hme2.trans (hme1.trans hme0_m6))))))),
            show sb + OFF_DIVTMP + 8 * 1 = sb + OFF_DIVTMP + 8 by omega, hdt_pres 8 (by decide), hsave_s6.2.1]
        · by_cases h19 : r = .x19
          · subst h19; rw [hrf .x19, hre8 .x19 (by decide), hx19_e7, rd_m6 e6 (hme6.trans (hme5.trans (hme4.trans (hme3.trans (hme2.trans (hme1.trans hme0_m6)))))),
              show sb + OFF_DIVTMP + 8 * 2 = sb + OFF_DIVTMP + 16 by omega, hdt_pres 16 (by decide), hsave_s6.2.2.1]
          · by_cases h20 : r = .x20
            · subst h20; rw [hrf .x20, hre8 .x20 (by decide), hre7 .x20 (by decide), hx20_e6, rd_m6 e5 (hme5.trans (hme4.trans (hme3.trans (hme2.trans (hme1.trans hme0_m6))))),
                show sb + OFF_DIVTMP + 8 * 3 = sb + OFF_DIVTMP + 24 by omega, hdt_pres 24 (by decide), hsave_s6.2.2.2.1]
            · by_cases h21 : r = .x21
              · subst h21; rw [hrf .x21, hre8 .x21 (by decide), hre7 .x21 (by decide), hre6 .x21 (by decide), hx21_e5, rd_m6 e4 (hme4.trans (hme3.trans (hme2.trans (hme1.trans hme0_m6)))),
                  show sb + OFF_DIVTMP + 8 * 4 = sb + OFF_DIVTMP + 32 by omega, hdt_pres 32 (by decide), hsave_s6.2.2.2.2.1]
              · by_cases h22 : r = .x22
                · subst h22; rw [hrf .x22, hre8 .x22 (by decide), hre7 .x22 (by decide), hre6 .x22 (by decide), hre5 .x22 (by decide), hx22_e4, rd_m6 e3 (hme3.trans (hme2.trans (hme1.trans hme0_m6))),
                    show sb + OFF_DIVTMP + 8 * 5 = sb + OFF_DIVTMP + 40 by omega, hdt_pres 40 (by decide), hsave_s6.2.2.2.2.2]
                · exact (hrf r).trans ((hre8 r h18).trans ((hre7 r h19).trans ((hre6 r h20).trans
                    ((hre5 r h21).trans ((hre4 r h22).trans ((hre3 r h1).trans ((hre2 r (lov_cs_notTemp hcs).1).trans
                      ((hre1 r (lov_cs_notTemp hcs).1).trans ((hre0 r (by rcases hcs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)).trans
                        ((hregm7 r hcs).trans ((hreg_gc r hcs h1).trans (hreg_u15_cs r hcs h1 h18 h19 h20 h21 h22)))))))))))),
    by rw [hrf .x10, hre8 .x10 (by decide), hre7 .x10 (by decide), hre6 .x10 (by decide), hre5 .x10 (by decide),
           hre4 .x10 (by decide), hre3 .x10 (by decide), hre2 .x10 (by decide), hre1 .x10 (by decide), hx10_val]⟩

end Submission.Step0
